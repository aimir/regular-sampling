/-
  Proof of TILT (full_proof.md II.6) from SWAP (ii), MV and uniqueness.
  * Tameness gives `λ_jk ∈ e^{±2C} λ` and `1 − λ_jk ∈ e^{±2C}(1 − λ)` for the density `λ` (`tame_pair`).
  * MV at the exposure step: `β*(child_S) = β| + η` with `‖η‖_∞ ≤ ρ = O_C(1/(λ m))` (`child_beta`).
  * One swap `S ↦ S − a + b` changes `L(S) = N(child_S) / Π_{j∈S} e^{β_j}` by a factor `≤ e^{κ}` (SWAP (ii) at the
    child, `κ = 2ρ + c₁/(λ_x (m − 1))`), any two rows are `≤ y_u` swaps apart, and `Σ_S L(S) Π_{j∈S} e^{β_j} = N(v)`.
-/
import RegularSampling.Full.RowDom
import RegularSampling.Full.NodeCount

namespace RegularSampling

open Finset

namespace TiltAux

/-! ### Pair bounds from tameness -/

section Pure

variable {m : ℕ}

theorem pair_le (β : Fin m → ℝ) (C : ℝ) (hsp : ∀ j k, |β j - β k| ≤ C) (j k j' k' : Fin m) :
    IM.logistic (β j + β k) ≤ Real.exp (2 * C) * IM.logistic (β j' + β k') := by
  have h := IM.logistic_add_le (β j' + β k') ((β j + β k) - (β j' + β k'))
  rw [show β j' + β k' + (β j + β k - (β j' + β k')) = β j + β k by ring] at h
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (IM.logistic_pos' _).le)
  calc |β j + β k - (β j' + β k')| = |(β j - β j') + (β k - β k')| := by ring_nf
    _ ≤ |β j - β j'| + |β k - β k'| := abs_add_le _ _
    _ ≤ C + C := add_le_add (hsp _ _) (hsp _ _)
    _ = 2 * C := by ring

theorem pair_le' (β : Fin m → ℝ) (C : ℝ) (hsp : ∀ j k, |β j - β k| ≤ C) (j k j' k' : Fin m) :
    1 - IM.logistic (β j + β k) ≤ Real.exp (2 * C) * (1 - IM.logistic (β j' + β k')) := by
  rw [IM.one_sub_logistic, IM.one_sub_logistic]
  have := pair_le (fun i => -β i) C (fun j k => by rw [show -β j - -β k = β k - β j by ring]; exact hsp k j)
    j k j' k'
  rw [neg_add, neg_add]
  exact this

theorem density_eq (hm : 2 ≤ m) (y : Fin m → ℕ) :
    IM.density (IM.completeHost m) y = (∑ j, (y j : ℝ)) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  unfold IM.density
  congr 1
  rw [sum_congr rfl fun j _ => by rw [RowDom.hostDeg_complete], sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : 1 ≤ m := by omega
  rw [Nat.cast_sub this, Nat.cast_one]

theorem sum_pairs_const (c : ℝ) : ∑ _i : Fin m, ∑ _l ∈ univ.erase _i, c = (m : ℝ) * ((m : ℝ) - 1) * c := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  ring

/-- **Pair bounds.** If `y` is `C`-tame on `K_m` (`m ≥ 2`) with density `λ`, then every `λ_jk = λ(β*_j + β*_k)` is in
`e^{±2C} λ` and every `1 − λ_jk` in `e^{±2C}(1 − λ)`. -/
theorem tame_pair (hm : 2 ≤ m) {C : ℝ} {y : Fin m → ℕ} (ht : IM.Tame C y) (j k : Fin m) :
    Real.exp (-(2 * C)) * IM.density (IM.completeHost m) y ≤ IM.logistic (IM.betaStar y j + IM.betaStar y k) ∧
      IM.logistic (IM.betaStar y j + IM.betaStar y k) ≤ Real.exp (2 * C) * IM.density (IM.completeHost m) y ∧
      Real.exp (-(2 * C)) * (1 - IM.density (IM.completeHost m) y) ≤
        1 - IM.logistic (IM.betaStar y j + IM.betaStar y k) ∧
      1 - IM.logistic (IM.betaStar y j + IM.betaStar y k) ≤
        Real.exp (2 * C) * (1 - IM.density (IM.completeHost m) y) := by
  set β := IM.betaStar y
  set p := IM.logistic (β j + β k)
  have hsum : ∑ i, (y i : ℝ) = ∑ i, ∑ l ∈ univ.erase i, IM.logistic (β i + β l) := by
    refine sum_congr rfl fun i _ => ?_
    have := (IM.MVAux.delta_complete' y β i).symm.trans (ht.1 i)
    unfold IM.degMap at this
    linarith
  have hM : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  rw [density_eq hm, hsum]
  have hC := ht.2
  have he : Real.exp (2 * C) * Real.exp (-(2 * C)) = 1 := by rw [← Real.exp_add]; simp
  have hep : 0 < Real.exp (2 * C) := Real.exp_pos _
  have hen : 0 < Real.exp (-(2 * C)) := Real.exp_pos _
  -- lower and upper bounds of every term against `p`
  have hlo : ∀ i l, Real.exp (-(2 * C)) * p ≤ IM.logistic (β i + β l) := fun i l => by
    have := pair_le β C hC j k i l
    calc Real.exp (-(2 * C)) * p ≤ Real.exp (-(2 * C)) * (Real.exp (2 * C) * IM.logistic (β i + β l)) :=
          mul_le_mul_of_nonneg_left this hen.le
      _ = IM.logistic (β i + β l) := by rw [← mul_assoc, mul_comm (Real.exp _), he, one_mul]
  have hhi : ∀ i l, IM.logistic (β i + β l) ≤ Real.exp (2 * C) * p := fun i l => pair_le β C hC i l j k
  have hlo' : ∀ i l, Real.exp (-(2 * C)) * (1 - p) ≤ 1 - IM.logistic (β i + β l) := fun i l => by
    have := pair_le' β C hC j k i l
    calc Real.exp (-(2 * C)) * (1 - p) ≤ Real.exp (-(2 * C)) * (Real.exp (2 * C) * (1 - IM.logistic (β i + β l))) :=
          mul_le_mul_of_nonneg_left this hen.le
      _ = 1 - IM.logistic (β i + β l) := by rw [← mul_assoc, mul_comm (Real.exp _), he, one_mul]
  have hhi' : ∀ i l, 1 - IM.logistic (β i + β l) ≤ Real.exp (2 * C) * (1 - p) := fun i l =>
    pair_le' β C hC i l j k
  set Ss := ∑ i, ∑ l ∈ univ.erase i, IM.logistic (β i + β l)
  have hS1 : (m : ℝ) * ((m : ℝ) - 1) * (Real.exp (-(2 * C)) * p) ≤ Ss := by
    rw [← sum_pairs_const]; exact sum_le_sum fun i _ => sum_le_sum fun l _ => hlo i l
  have hS2 : Ss ≤ (m : ℝ) * ((m : ℝ) - 1) * (Real.exp (2 * C) * p) := by
    rw [← sum_pairs_const]; exact sum_le_sum fun i _ => sum_le_sum fun l _ => hhi i l
  have hS3 : (m : ℝ) * ((m : ℝ) - 1) * (Real.exp (-(2 * C)) * (1 - p)) ≤ (m : ℝ) * ((m : ℝ) - 1) - Ss := by
    have : ∑ i : Fin m, ∑ l ∈ univ.erase i, (1 - IM.logistic (β i + β l)) = (m : ℝ) * ((m : ℝ) - 1) - Ss := by
      simp only [sum_sub_distrib]; rw [show (∑ i : Fin m, ∑ l ∈ univ.erase i, (1 : ℝ)) =
        (m : ℝ) * ((m : ℝ) - 1) * 1 from sum_pairs_const 1, mul_one]
    rw [← this, ← sum_pairs_const]; exact sum_le_sum fun i _ => sum_le_sum fun l _ => hlo' i l
  have hS4 : (m : ℝ) * ((m : ℝ) - 1) - Ss ≤ (m : ℝ) * ((m : ℝ) - 1) * (Real.exp (2 * C) * (1 - p)) := by
    have : ∑ i : Fin m, ∑ l ∈ univ.erase i, (1 - IM.logistic (β i + β l)) = (m : ℝ) * ((m : ℝ) - 1) - Ss := by
      simp only [sum_sub_distrib]; rw [show (∑ i : Fin m, ∑ l ∈ univ.erase i, (1 : ℝ)) =
        (m : ℝ) * ((m : ℝ) - 1) * 1 from sum_pairs_const 1, mul_one]
    rw [← this, ← sum_pairs_const]; exact sum_le_sum fun i _ => sum_le_sum fun l _ => hhi' i l
  have hlam : Ss / ((m : ℝ) * ((m : ℝ) - 1)) * ((m : ℝ) * ((m : ℝ) - 1)) = Ss := div_mul_cancel₀ Ss hM.ne'
  have hlam1 : (m : ℝ) * ((m : ℝ) - 1) * (1 - Ss / ((m : ℝ) * ((m : ℝ) - 1))) = (m : ℝ) * ((m : ℝ) - 1) - Ss := by
    rw [mul_sub, mul_one, mul_comm _ (Ss / _), hlam]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : Ss / ((m : ℝ) * ((m : ℝ) - 1)) ≤ Real.exp (2 * C) * p := by
      rw [div_le_iff₀ hM]; linarith
    calc Real.exp (-(2 * C)) * (Ss / ((m : ℝ) * ((m : ℝ) - 1)))
        ≤ Real.exp (-(2 * C)) * (Real.exp (2 * C) * p) := mul_le_mul_of_nonneg_left h1 hen.le
      _ = p := by rw [← mul_assoc, mul_comm (Real.exp _), he, one_mul]
  · have h1 : Real.exp (-(2 * C)) * p ≤ Ss / ((m : ℝ) * ((m : ℝ) - 1)) := by rw [le_div_iff₀ hM]; linarith
    calc p = Real.exp (2 * C) * (Real.exp (-(2 * C)) * p) := by rw [← mul_assoc, he, one_mul]
      _ ≤ Real.exp (2 * C) * (Ss / ((m : ℝ) * ((m : ℝ) - 1))) := mul_le_mul_of_nonneg_left h1 hep.le
  · have h1 : 1 - Ss / ((m : ℝ) * ((m : ℝ) - 1)) ≤ Real.exp (2 * C) * (1 - p) := by
      have h2 : (m : ℝ) * ((m : ℝ) - 1) * (1 - Ss / ((m : ℝ) * ((m : ℝ) - 1))) ≤
          (m : ℝ) * ((m : ℝ) - 1) * (Real.exp (2 * C) * (1 - p)) := by rw [hlam1]; exact hS4
      exact le_of_mul_le_mul_left h2 hM
    calc Real.exp (-(2 * C)) * (1 - Ss / ((m : ℝ) * ((m : ℝ) - 1)))
        ≤ Real.exp (-(2 * C)) * (Real.exp (2 * C) * (1 - p)) := mul_le_mul_of_nonneg_left h1 hen.le
      _ = 1 - p := by rw [← mul_assoc, mul_comm (Real.exp _), he, one_mul]
  · have h1 : Real.exp (-(2 * C)) * (1 - p) ≤ 1 - Ss / ((m : ℝ) * ((m : ℝ) - 1)) := by
      have h2 : (m : ℝ) * ((m : ℝ) - 1) * (Real.exp (-(2 * C)) * (1 - p)) ≤
          (m : ℝ) * ((m : ℝ) - 1) * (1 - Ss / ((m : ℝ) * ((m : ℝ) - 1))) := by rw [hlam1]; exact hS3
      exact le_of_mul_le_mul_left h2 hM
    calc 1 - p = Real.exp (2 * C) * (Real.exp (-(2 * C)) * (1 - p)) := by rw [← mul_assoc, he, one_mul]
      _ ≤ Real.exp (2 * C) * (1 - Ss / ((m : ℝ) * ((m : ℝ) - 1))) := mul_le_mul_of_nonneg_left h1 hep.le

end Pure

/-! ### MV at the exposure step -/

section Child

variable {n : ℕ} {d : ℕ} {v : RegNode n}

open FullParams

theorem degMap_restrict (hsol : ∀ j, IM.delta (IM.completeHost v.m) (resSeq d v) (IM.betaStar (resSeq d v)) j = 0)
    {u : Fin n} (hu : u ∈ v.residual) (c : RegNode n) (hcres : c.residual = v.residual.erase u) (i : Fin c.m) :
    IM.degMap (fun k => betaAt d v ((c.residual.orderIsoOfFin (k := c.m) rfl) k)) i =
      v.resDeg d ((c.residual.orderIsoOfFin (k := c.m) rfl) i) -
        pEdge d v ((c.residual.orderIsoOfFin (k := c.m) rfl) i) u := by
  set e := c.residual.orderIsoOfFin (k := c.m) rfl
  set j : Fin n := (e i : Fin n)
  have hjc : j ∈ c.residual := (e i).2
  have hjv : j ∈ v.residual := by rw [hcres] at hjc; exact (mem_erase.1 hjc).2
  have hju : j ≠ u := by rw [hcres] at hjc; exact (mem_erase.1 hjc).1
  set f : Fin n → ℝ := fun l => pEdge d v j l
  have h1 : IM.degMap (fun k => betaAt d v (e k)) i = ∑ l ∈ c.residual, f l - f j := by
    unfold IM.degMap
    rw [CBAux.sum_residual (v := c) f, ← add_sum_erase _ _ (mem_univ i)]
    simp only [f, pEdge, j]
    ring
  have h2 : ∑ l ∈ v.residual.erase j, f l = v.resDeg d j := CBAux.mean_pEdge hsol hjv
  have h3 : ∑ l ∈ v.residual, f l = f j + ∑ l ∈ v.residual.erase j, f l := (add_sum_erase _ _ hjv).symm
  have h4 : ∑ l ∈ v.residual, f l = f u + ∑ l ∈ v.residual.erase u, f l := (add_sum_erase _ _ hu).symm
  rw [h1, hcres]
  simp only [f] at h2 h3 h4 ⊢
  linarith

/-- **MV (a) at the exposure step.** If the weights `λ′` within `2` of the parent's pair sums are in `[w̲, w̄]` and
`ρ = Ξ(w̲/w̄)/((m − 2) w̲) < 1`, then `|β*(child_S)_j − β*_j| ≤ ρ` for every vertex `j` of the child. -/
theorem child_beta (hsol : ∀ j, IM.delta (IM.completeHost v.m) (resSeq d v) (IM.betaStar (resSeq d v)) j = 0)
    {u : Fin n} (hu : u ∈ v.residual) {S : Finset (Fin n)} (hS : S ⊆ v.cands d u) (hm : 7 ≤ v.m)
    (wlo whi : ℝ) (hwlo : 0 < wlo)
    (hw : ∀ j ∈ v.residual, ∀ k ∈ v.residual, j ≠ k → ∀ x, |x - (betaAt d v j + betaAt d v k)| ≤ 2 →
      wlo ≤ IM.logisticDeriv x ∧ IM.logisticDeriv x ≤ whi)
    (hρ : IM.xi (wlo / whi) / (((v.m : ℝ) - 2) * wlo) < 1) :
    ∀ j ∈ v.residual.erase u,
      |betaAt d (v.expose u S) j - betaAt d v j| ≤ IM.xi (wlo / whi) / (((v.m : ℝ) - 2) * wlo) := by
  set c := v.expose u S with hc
  set e := c.residual.orderIsoOfFin (k := c.m) rfl with he
  have hcres : c.residual = v.residual.erase u := RegNode.residual_expose hu
  have hcm : c.m = v.m - 1 := by
    show c.residual.card = v.residual.card - 1
    rw [hcres, card_erase_of_mem hu]
  have hcm6 : 6 ≤ c.m := by omega
  have hcmR : ((c.m : ℝ) - 1) = (v.m : ℝ) - 2 := by
    rw [hcm, Nat.cast_sub (by omega : 1 ≤ v.m)]; push_cast; ring
  have hmem : ∀ i, (e i : Fin n) ∈ v.residual.erase u := fun i => hcres ▸ (e i).2
  set βc : Fin c.m → ℝ := fun k => betaAt d v (e k) with hβc
  set Δ : Fin c.m → ℝ := fun i => (resSeq d c i : ℝ) - IM.degMap βc i with hΔ
  have hΔb : ∀ i, |Δ i| ≤ 1 := by
    intro i
    have hj := hmem i
    have hr := RegNode.resDeg_expose (d := d) hu (mem_erase.1 hj).2 (mem_erase.1 hj).1 hS
    have hdm : IM.degMap βc i = v.resDeg d (e i) - pEdge d v (e i) u := degMap_restrict (d := d) hsol hu c hcres i
    have hp0 := CBAux.logistic_pos (betaAt d v (e i) + betaAt d v u)
    have hp1 := CBAux.logistic_lt_one (betaAt d v (e i) + betaAt d v u)
    have hrs : (resSeq d c i : ℝ) = c.resDeg d (e i) := by rw [CBAux.resSeq_iso (v := c)]
    simp only [hΔ]
    rw [hrs, hdm]
    unfold pEdge
    split_ifs at hr with hiS
    · have hr' : ((c.resDeg d (e i) : ℚ) : ℝ) = ((v.resDeg d (e i) : ℚ) : ℝ) - 1 := by rw [hr]; push_cast; ring
      push_cast at hr'
      rw [hr', abs_le]; constructor <;> linarith
    · have hr' : ((c.resDeg d (e i) : ℚ) : ℝ) = ((v.resDeg d (e i) : ℚ) : ℝ) := by rw [hr]; push_cast; ring
      push_cast at hr'
      rw [hr', abs_le]; constructor <;> linarith
  have hw' : ∀ i k, i ≠ k → ∀ x, |x - (βc i + βc k)| ≤ 2 * 1 →
      wlo ≤ IM.logisticDeriv x ∧ IM.logisticDeriv x ≤ whi := by
    intro i k hik x hx
    refine hw _ (mem_erase.1 (hmem i)).2 _ (mem_erase.1 (hmem k)).2 ?_ x (by simpa using hx)
    intro h
    exact hik (e.injective (Subtype.ext h))
  have hρ' : 1 * IM.xi (wlo / whi) / (((c.m : ℝ) - 1) * wlo) < 1 := by rw [hcmR, one_mul]; exact hρ
  obtain ⟨η, hη1, hη2, -⟩ := IM.mv hcm6 βc Δ 1 1 wlo whi one_pos hwlo hw' hΔb hρ'
  have hdeg : ∀ i, IM.degMap (βc + η) i = resSeq d c i := by
    intro i; rw [hη1 i]; simp only [hΔ]; ring
  have hβ := IM.sol_unique (by omega) (resSeq d c) (βc + η) hdeg
  intro j hj
  have hjc : j ∈ c.residual := hcres ▸ hj
  obtain ⟨i, hi⟩ : ∃ i, (e i : Fin n) = j := ⟨e.symm ⟨j, hjc⟩, by simp⟩
  have hb := CBAux.betaAt_iso (d := d) (v := c) i
  rw [hβ, hi] at hb
  rw [hb]
  simp only [Pi.add_apply, hβc, hi, add_sub_cancel_left]
  have := hη2 i
  rw [hcmR, one_mul] at this
  exact this

end Child

/-! ### One swap -/

section Swap

variable {n : ℕ} {d : ℕ} {v : RegNode n}

open FullParams

theorem resDeg_pos_of_cands {u b : Fin n} (hb : b ∈ v.cands d u) : 1 ≤ v.resDeg d b :=
  (mem_filter.1 hb).2

/-- The child sequence of `S − a + b` is the child sequence of `S` with `a` raised and `b` lowered. -/
theorem resSeq_swap {u : Fin n} (hu : u ∈ v.residual) {S : Finset (Fin n)} (hS : S ⊆ v.cands d u) {a b : Fin n}
    (ha : a ∈ S) (hb : b ∈ v.cands d u) (hbS : b ∉ S) (a' b' : Fin (v.expose u S).m)
    (ha' : (((v.expose u S).residual.orderIsoOfFin (k := (v.expose u S).m) rfl) a' : Fin n) = a)
    (hb' : (((v.expose u S).residual.orderIsoOfFin (k := (v.expose u S).m) rfl) b' : Fin n) = b) :
    ∀ i : Fin (v.expose u S).m,
      resSeq d (v.expose u (insert b (S.erase a))) i = IM.swapSeq (resSeq d (v.expose u S)) a' b' i := by
  have hab : a ≠ b := fun h => hbS (h ▸ ha)
  have hS' : insert b (S.erase a) ⊆ v.cands d u :=
    insert_subset hb ((erase_subset _ _).trans hS)
  intro i
  set e := (v.expose u S).residual.orderIsoOfFin (k := (v.expose u S).m) rfl with he
  have hj : (e i : Fin n) ∈ v.residual.erase u := RegNode.residual_expose hu ▸ (e i).2
  have hjv := (mem_erase.1 hj).2
  have hju := (mem_erase.1 hj).1
  have hL : resSeq d (v.expose u (insert b (S.erase a))) i = (v.expose u (insert b (S.erase a))).resDeg d (e i) := rfl
  have hx : ∀ k, resSeq d (v.expose u S) k = (v.expose u S).resDeg d (e k) := fun k => rfl
  have r1 := RegNode.resDeg_expose (d := d) hu hjv hju hS'
  have r0 := RegNode.resDeg_expose (d := d) hu hjv hju hS
  rw [hL]
  simp only [IM.swapSeq, Function.update_apply]
  by_cases hib : i = b'
  · subst hib
    rw [if_pos rfl, hx]
    rw [hb'] at r0 r1 ⊢
    rw [if_pos (mem_insert_self _ _)] at r1
    rw [if_neg hbS] at r0
    have hpos := resDeg_pos_of_cands hb
    have h1 : ((v.expose u (insert b (S.erase a))).resDeg d b : ℚ) + 1 = (v.expose u S).resDeg d b := by linarith
    have h2 : (v.expose u (insert b (S.erase a))).resDeg d b + 1 = (v.expose u S).resDeg d b := by exact_mod_cast h1
    omega
  · rw [if_neg hib]
    by_cases hia : i = a'
    · subst hia
      rw [if_pos rfl, hx]
      rw [ha'] at r0 r1 ⊢
      rw [if_neg (by simp [hab])] at r1
      rw [if_pos ha] at r0
      have h1 : ((v.expose u (insert b (S.erase a))).resDeg d a : ℚ) = (v.expose u S).resDeg d a + 1 := by linarith
      exact_mod_cast h1
    · rw [if_neg hia, hx]
      have hja : (e i : Fin n) ≠ a := fun h => hia (e.injective (Subtype.ext (h.trans ha'.symm)))
      have hjb : (e i : Fin n) ≠ b := fun h => hib (e.injective (Subtype.ext (h.trans hb'.symm)))
      have hmem : (e i : Fin n) ∈ insert b (S.erase a) ↔ (e i : Fin n) ∈ S := by simp [hja, hjb]
      have h1 : ((v.expose u (insert b (S.erase a))).resDeg d (e i) : ℚ) = (v.expose u S).resDeg d (e i) := by
        rw [r0, r1]; simp only [hmem]
      exact_mod_cast h1

/-- **One swap.** With SWAP (ii) at the child of `S` (error `τ ≤ t < 1`) and MV (a) (`|β*(child) − β| ≤ ρ`),
`N(child_{S−a+b}) ≤ e^{β_b − β_a + 2ρ + t} N(child_S)`. -/
theorem swap_step (hv : v.Consistent d) {u : Fin n} (hu : u ∈ v.residual) {S : Finset (Fin n)}
    (hS : S ∈ v.nbhds d u) {a b : Fin n} (ha : a ∈ S) (hb : b ∈ v.cands d u) (hbS : b ∉ S)
    (σ B C c₁ ρ t : ℝ)
    (hSW : ∀ x : Fin (v.expose u S).m → ℕ, ∀ a b : Fin (v.expose u S).m, a ≠ b → 1 ≤ x b →
      IM.IIone σ B C x → IM.IIone σ B C (IM.swapSeq x a b) →
        |(IM.count (IM.completeHost (v.expose u S).m) (IM.swapSeq x a b) : ℝ) /
            IM.count (IM.completeHost (v.expose u S).m) x - Real.exp (IM.betaStar x b - IM.betaStar x a)| ≤
          c₁ / (IM.density (IM.completeHost (v.expose u S).m) x * (v.expose u S).m) *
            Real.exp (IM.betaStar x b - IM.betaStar x a))
    (hII : IM.IIone σ B C (resSeq d (v.expose u S)))
    (hII' : IM.IIone σ B C (resSeq d (v.expose u (insert b (S.erase a)))))
    (hβ : ∀ j ∈ v.residual.erase u, |betaAt d (v.expose u S) j - betaAt d v j| ≤ ρ)
    (ht : c₁ / (IM.density (IM.completeHost (v.expose u S).m) (resSeq d (v.expose u S)) * (v.expose u S).m) ≤ t)
    (ht1 : t < 1) :
    (((v.expose u (insert b (S.erase a))).completions d).card : ℝ) ≤
      Real.exp (betaAt d v b - betaAt d v a + 2 * ρ + t) * ((v.expose u S).completions d).card := by
  have hSc : S ⊆ v.cands d u := (mem_powersetCard.1 hS).1
  have hcres : (v.expose u S).residual = v.residual.erase u := RegNode.residual_expose hu
  have hcand : ∀ j ∈ v.cands d u, j ∈ v.residual.erase u := fun j hj => (mem_filter.1 hj).1
  have haR : a ∈ (v.expose u S).residual := by rw [hcres]; exact hcand a (hSc ha)
  have hbR : b ∈ (v.expose u S).residual := by rw [hcres]; exact hcand b hb
  have hab : a ≠ b := fun h => hbS (h ▸ ha)
  set e := (v.expose u S).residual.orderIsoOfFin (k := (v.expose u S).m) rfl with he
  set a' := e.symm ⟨a, haR⟩
  set b' := e.symm ⟨b, hbR⟩
  have ha' : (e a' : Fin n) = a := by simp [a']
  have hb' : (e b' : Fin n) = b := by simp [b']
  have hab' : a' ≠ b' := fun h => hab (by rw [← ha', ← hb', h])
  set x := resSeq d (v.expose u S) with hxdef
  have hx' := resSeq_swap (d := d) hu hSc ha hb hbS a' b' ha' hb'
  have hfun : (resSeq d (v.expose u (insert b (S.erase a))) : Fin (v.expose u S).m → ℕ) = IM.swapSeq x a' b' :=
    funext hx'
  have hS' : insert b (S.erase a) ∈ v.nbhds d u := by
    refine mem_powersetCard.2 ⟨insert_subset hb ((erase_subset _ _).trans hSc), ?_⟩
    rw [card_insert_of_notMem (by simp [hbS]), card_erase_of_mem ha, (mem_powersetCard.1 hS).2]
    have : 1 ≤ S.card := card_pos.2 ⟨a, ha⟩
    have h2 := (mem_powersetCard.1 hS).2
    omega
  have hN : (((v.expose u S).completions d).card : ℝ) = IM.count (IM.completeHost (v.expose u S).m) x := by
    rw [NodeCount.card_completions d _ (RowDom.consistent_expose hv hu hS)]
  have hN' : (((v.expose u (insert b (S.erase a))).completions d).card : ℝ) =
      IM.count (IM.completeHost (v.expose u S).m) (IM.swapSeq x a' b') := by
    rw [NodeCount.card_completions d _ (RowDom.consistent_expose hv hu hS')]
    exact congrArg (fun z => ((IM.count (IM.completeHost (v.expose u S).m) z : ℕ) : ℝ)) hfun
  have hII'' : IM.IIone σ B C (IM.swapSeq x a' b') := by
    have h : IM.IIone σ B C (resSeq d (v.expose u (insert b (S.erase a))) : Fin (v.expose u S).m → ℕ) := hII'
    rwa [hfun] at h
  have hxb : 1 ≤ x b' := by
    have h0 := RegNode.resDeg_expose (d := d) hu (mem_erase.1 (hcand b hb)).2 (mem_erase.1 (hcand b hb)).1 hSc
    rw [if_neg hbS] at h0
    have h1 : (v.expose u S).resDeg d b = v.resDeg d b := by exact_mod_cast (by linarith : ((v.expose u S).resDeg d b : ℚ) = v.resDeg d b)
    show 1 ≤ (v.expose u S).resDeg d (e b')
    rw [hb', h1]; exact resDeg_pos_of_cands hb
  have hsw := hSW x a' b' hab' hxb hII hII''
  set τ := c₁ / (IM.density (IM.completeHost (v.expose u S).m) x * (v.expose u S).m)
  set E := Real.exp (IM.betaStar x b' - IM.betaStar x a')
  set Nx := (IM.count (IM.completeHost (v.expose u S).m) x : ℝ)
  set Ny := (IM.count (IM.completeHost (v.expose u S).m) (IM.swapSeq x a' b') : ℝ)
  have hE : 0 < E := Real.exp_pos _
  have hNx : 0 < Nx := by
    have hNx0 : (0 : ℝ) ≤ Nx := Nat.cast_nonneg _
    rcases hNx0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, div_zero, zero_sub, abs_neg, abs_of_pos hE] at hsw
      have : 1 ≤ τ := by
        have := le_of_mul_le_mul_right (by linarith : 1 * E ≤ τ * E) hE
        linarith
      linarith
  have hratio : Ny / Nx ≤ E + τ * E := by
    have := (abs_le.1 hsw).2; linarith
  have hNy : Ny ≤ E * (1 + τ) * Nx := by
    rw [div_le_iff₀ hNx] at hratio; linarith
  have hβb : IM.betaStar x b' = betaAt d (v.expose u S) b := by
    rw [← hb']; exact (CBAux.betaAt_iso (v := v.expose u S) b').symm
  have hβa : IM.betaStar x a' = betaAt d (v.expose u S) a := by
    rw [← ha']; exact (CBAux.betaAt_iso (v := v.expose u S) a').symm
  have h1 := hβ b (hcand b hb)
  have h2 := hβ a (hcand a (hSc ha))
  have hEle : E ≤ Real.exp (betaAt d v b - betaAt d v a + 2 * ρ) := by
    refine Real.exp_le_exp.2 ?_
    rw [hβb, hβa]
    rw [abs_le] at h1 h2
    linarith [h1.2, h2.1]
  have hτ : 1 + τ ≤ Real.exp t := by
    have := Real.add_one_le_exp τ
    linarith [Real.exp_le_exp.2 ht]
  rw [hN', hN]
  have hEt : E * (1 + τ) ≤ E * Real.exp t := mul_le_mul_of_nonneg_left hτ hE.le
  calc Ny ≤ E * (1 + τ) * Nx := hNy
    _ ≤ E * Real.exp t * Nx := mul_le_mul_of_nonneg_right hEt hNx.le
    _ ≤ Real.exp (betaAt d v b - betaAt d v a + 2 * ρ) * Real.exp t * Nx := by
        gcongr
    _ = Real.exp (betaAt d v b - betaAt d v a + 2 * ρ + t) * Nx := by rw [← Real.exp_add]

end Swap

/-! ### Swap paths and averaging -/

section Comb

variable {α : Type*} [DecidableEq α]

theorem swap_mem {C : Finset α} {y : ℕ} {S : Finset α} (hS : S ∈ C.powersetCard y) {a b : α} (ha : a ∈ S)
    (hb : b ∈ C) (hbS : b ∉ S) : insert b (S.erase a) ∈ C.powersetCard y := by
  obtain ⟨hSC, hcard⟩ := mem_powersetCard.1 hS
  refine mem_powersetCard.2 ⟨insert_subset hb ((erase_subset _ _).trans hSC), ?_⟩
  rw [card_insert_of_notMem (by simp [hbS]), card_erase_of_mem ha]
  have : 1 ≤ S.card := card_pos.2 ⟨a, ha⟩
  omega

/-- **Swap paths.** If one swap changes `L` by a factor `≤ F`, then `L(T) ≤ F^{|S ∖ T|} L(S)` for any two
`y`-subsets `S, T` of `C`. -/
theorem path_bound (C : Finset α) (y : ℕ) (L : Finset α → ℝ) (F : ℝ) (hF : 1 ≤ F)
    (hL : ∀ S ∈ C.powersetCard y, 0 ≤ L S)
    (hstep : ∀ S ∈ C.powersetCard y, ∀ a ∈ S, ∀ b ∈ C, b ∉ S → L (insert b (S.erase a)) ≤ F * L S) :
    ∀ k : ℕ, ∀ S ∈ C.powersetCard y, ∀ T ∈ C.powersetCard y, (S \ T).card = k → L T ≤ F ^ k * L S := by
  intro k
  induction k with
  | zero =>
    intro S hS T hT hk
    have hsub : S ⊆ T := by
      intro x hx; by_contra h
      have : x ∈ S \ T := mem_sdiff.2 ⟨hx, h⟩
      rw [card_eq_zero.1 hk] at this; simp at this
    have hST : S = T := eq_of_subset_of_card_le hsub (by
      rw [(mem_powersetCard.1 hS).2, (mem_powersetCard.1 hT).2])
    subst hST; simp
  | succ k ih =>
    intro S hS T hT hk
    obtain ⟨a, haST⟩ : (S \ T).Nonempty := card_pos.1 (by omega)
    have hTS : (T \ S).card = (S \ T).card := by
      have h1 := card_sdiff_add_card_inter S T
      have h2 := card_sdiff_add_card_inter T S
      rw [inter_comm] at h2
      rw [(mem_powersetCard.1 hS).2] at h1
      rw [(mem_powersetCard.1 hT).2] at h2
      omega
    obtain ⟨b, hbTS⟩ : (T \ S).Nonempty := card_pos.1 (by omega)
    have ha := (mem_sdiff.1 haST).1
    have haT := (mem_sdiff.1 haST).2
    have hbT := (mem_sdiff.1 hbTS).1
    have hbS := (mem_sdiff.1 hbTS).2
    have hbC : b ∈ C := (mem_powersetCard.1 hT).1 hbT
    have hS' := swap_mem hS ha hbC hbS
    have hk' : (insert b (S.erase a) \ T).card = k := by
      have : insert b (S.erase a) \ T = (S \ T).erase a := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨h1 | ⟨h1, h2⟩, h3⟩
          · subst h1; exact absurd hbT h3
          · exact ⟨h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
      rw [this, card_erase_of_mem haST]; omega
    have h1 := ih _ hS' T hT hk'
    have h2 := hstep S hS a ha b hbC hbS
    have hFk : 0 ≤ F ^ k := pow_nonneg (by linarith) k
    calc L T ≤ F ^ k * L (insert b (S.erase a)) := h1
      _ ≤ F ^ k * (F * L S) := mul_le_mul_of_nonneg_left h2 hFk
      _ = F ^ (k + 1) * L S := by ring

/-- **Averaging.** If `Σ L W = N`, `Σ W = Z > 0` and `L(j) ≤ M L(i)` for all `i, j`, then `L(j) ≤ M N/Z`. -/
theorem avg_bound {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (L W : ι → ℝ) (Nv Z M : ℝ)
    (hW : ∀ i ∈ s, 0 ≤ W i) (hZ : Z = ∑ i ∈ s, W i) (hZpos : 0 < Z) (hN : ∑ i ∈ s, L i * W i = Nv)
    (hM : ∀ i ∈ s, ∀ j ∈ s, L j ≤ M * L i) (hM0 : 0 ≤ M) :
    ∀ j ∈ s, L j ≤ M * (Nv / Z) := by
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image s L hs
  have h1 : L i₀ * Z ≤ Nv := by
    rw [hZ, mul_sum, ← hN]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hmin i hi) (hW i hi)
  have h2 : L i₀ ≤ Nv / Z := by rw [le_div_iff₀ hZpos]; exact h1
  intro j hj
  exact (hM i₀ hi₀ j hj).trans (mul_le_mul_of_nonneg_left h2 hM0)

end Comb

/-! ### TILT at one node -/

section Node

variable {n : ℕ} {d : ℕ} {v : RegNode n}

open FullParams

/-- **TILT at a node**, from the one-swap bound `N(child_{S−a+b}) ≤ e^{β_b − β_a + κ} N(child_S)` and
`y_u κ ≤ K₃`. -/
theorem tilt_node {u : Fin n} (hu : u ∈ v.residual) (κ K₃ : ℝ) (hκ : 0 ≤ κ)
    (hyκ : (v.resDeg d u : ℝ) * κ ≤ K₃)
    (hswap : ∀ S ∈ v.nbhds d u, ∀ a ∈ S, ∀ b ∈ v.cands d u, b ∉ S →
      (((v.expose u (insert b (S.erase a))).completions d).card : ℝ) ≤
        Real.exp (betaAt d v b - betaAt d v a + κ) * ((v.expose u S).completions d).card) :
    ∀ S ∈ v.nbhds d u,
      (((v.expose u S).completions d).card : ℝ) ≤ Real.exp K₃ * qBeta d v u S * (v.completions d).card := by
  set w := weight d v with hw
  set W : Finset (Fin n) → ℝ := fun S => ∏ j ∈ S, w j with hW
  set Nc : Finset (Fin n) → ℝ := fun S => (((v.expose u S).completions d).card : ℝ) with hNc
  set L : Finset (Fin n) → ℝ := fun S => Nc S / W S with hL
  have hw0 : ∀ j, 0 < w j := fun j => Real.exp_pos _
  have hW0 : ∀ S, 0 < W S := fun S => prod_pos fun j _ => hw0 j
  have hL0 : ∀ S, 0 ≤ L S := fun S => div_nonneg (Nat.cast_nonneg _) (hW0 S).le
  have hNL : ∀ S, Nc S = L S * W S := fun S => by simp only [hL]; rw [div_mul_cancel₀ _ (hW0 S).ne']
  -- one swap multiplies `L` by at most `e^κ`
  have hstep : ∀ S ∈ (v.cands d u).powersetCard (v.resDeg d u), ∀ a ∈ S, ∀ b ∈ v.cands d u, b ∉ S →
      L (insert b (S.erase a)) ≤ Real.exp κ * L S := by
    intro S hS a ha b hb hbS
    have h1 := hswap S hS a ha b hb hbS
    have hW' : W (insert b (S.erase a)) * w a = W S * w b := by
      simp only [hW]
      rw [prod_insert (by simp [hbS]), ← mul_prod_erase S w ha]
      ring
    have hexp : Real.exp (betaAt d v b - betaAt d v a + κ) = w b / w a * Real.exp κ := by
      simp only [hw, weight]
      rw [Real.exp_add, Real.exp_sub]
    have hwa := hw0 a
    have hWS := hW0 S
    have hWS' : W (insert b (S.erase a)) = W S * w b / w a := by
      rw [eq_div_iff hwa.ne']; exact hW'
    have h1' : Nc (insert b (S.erase a)) ≤ w b / w a * Real.exp κ * Nc S := by rw [← hexp]; exact h1
    show Nc (insert b (S.erase a)) / W (insert b (S.erase a)) ≤ Real.exp κ * (Nc S / W S)
    rw [div_le_iff₀ (hW0 _)]
    calc Nc (insert b (S.erase a)) ≤ w b / w a * Real.exp κ * Nc S := h1'
      _ = Real.exp κ * (Nc S / W S) * W (insert b (S.erase a)) := by
          rw [hWS']; field_simp
  -- any two rows
  have hpath : ∀ S ∈ v.nbhds d u, ∀ T ∈ v.nbhds d u, L T ≤ Real.exp K₃ * L S := by
    intro S hS T hT
    have hk := path_bound (v.cands d u) (v.resDeg d u) L (Real.exp κ) (Real.one_le_exp hκ) (fun S _ => hL0 S)
      hstep _ S hS T hT rfl
    have hkle : (S \ T).card ≤ v.resDeg d u :=
      (card_le_card sdiff_subset).trans (mem_powersetCard.1 hS).2.le
    have hpow : Real.exp κ ^ (S \ T).card ≤ Real.exp K₃ := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (by exact_mod_cast hkle) hκ).trans hyκ)
    exact hk.trans (mul_le_mul_of_nonneg_right hpow (hL0 S))
  -- `Σ_S N(child_S) = N(v)`
  have hsum : ∑ S ∈ v.nbhds d u, L S * W S = (v.completions d).card := by
    rw [← sum_congr rfl fun S _ => hNL S]
    have := RowDom.sum_split d hu (fun _ => (1 : ℝ))
    simpa [hNc] using this.symm
  intro S hS
  have hne : (v.nbhds d u).Nonempty := ⟨S, hS⟩
  have hZ : 0 < ∑ T ∈ v.nbhds d u, W T := sum_pos (fun T _ => hW0 T) hne
  have havg := avg_bound (v.nbhds d u) hne L W _ _ (Real.exp K₃) (fun T _ => (hW0 T).le) rfl hZ hsum hpath
    (Real.exp_pos _).le S hS
  have hq : qBeta d v u S = W S / ∑ T ∈ v.nbhds d u, W T := by
    unfold qBeta
    rw [← Multiset.map_coe, Finset.sort_eq, Finset.esymm_map_val]
    rfl
  rw [hq]
  have hNS := hNL S
  simp only [hNc] at hNS
  rw [hNS]
  calc L S * W S ≤ Real.exp K₃ * ((v.completions d).card / ∑ T ∈ v.nbhds d u, W T) * W S :=
        mul_le_mul_of_nonneg_right havg (hW0 S).le
    _ = Real.exp K₃ * (W S / ∑ T ∈ v.nbhds d u, W T) * (v.completions d).card := by ring

end Node

/-! ### Node facts from II.1 -/

section Facts

variable {n : ℕ} {d : ℕ} {v : RegNode n}

open FullParams

theorem exists_iso {j : Fin n} (hj : j ∈ v.residual) :
    ∃ i : Fin v.m, ((v.residual.orderIsoOfFin (k := v.m) rfl) i : Fin n) = j :=
  ⟨(v.residual.orderIsoOfFin (k := v.m) rfl).symm ⟨j, hj⟩, by simp⟩

theorem node_pair (hm : 2 ≤ v.m) {C : ℝ} (ht : IM.Tame C (resSeq d v)) {j k : Fin n} (hj : j ∈ v.residual)
    (hk : k ∈ v.residual) :
    Real.exp (-(2 * C)) * IM.density (IM.completeHost v.m) (resSeq d v) ≤ pEdge d v j k ∧
      pEdge d v j k ≤ Real.exp (2 * C) * IM.density (IM.completeHost v.m) (resSeq d v) ∧
      Real.exp (-(2 * C)) * (1 - IM.density (IM.completeHost v.m) (resSeq d v)) ≤ 1 - pEdge d v j k ∧
      1 - pEdge d v j k ≤ Real.exp (2 * C) * (1 - IM.density (IM.completeHost v.m) (resSeq d v)) := by
  obtain ⟨i, hi⟩ := exists_iso hj
  obtain ⟨l, hl⟩ := exists_iso hk
  have hp : pEdge d v j k = IM.logistic (IM.betaStar (resSeq d v) i + IM.betaStar (resSeq d v) l) := by
    unfold pEdge; rw [← hi, ← hl, CBAux.betaAt_iso, CBAux.betaAt_iso]
  rw [hp]
  exact tame_pair hm ht i l

theorem resDeg_le (hm : 2 ≤ v.m) {C : ℝ} (ht : IM.Tame C (resSeq d v)) {u : Fin n} (hu : u ∈ v.residual) :
    (v.resDeg d u : ℝ) ≤ Real.exp (2 * C) * IM.density (IM.completeHost v.m) (resSeq d v) * ((v.m : ℝ) - 1) := by
  rw [← CBAux.mean_pEdge ht.1 hu]
  calc ∑ j ∈ v.residual.erase u, pEdge d v u j
      ≤ ∑ _j ∈ v.residual.erase u, Real.exp (2 * C) * IM.density (IM.completeHost v.m) (resSeq d v) :=
        sum_le_sum fun j hj => (node_pair hm ht hu (mem_erase.1 hj).2).2.1
    _ = _ := by
        rw [sum_const, card_erase_of_mem hu, nsmul_eq_mul]
        have : v.residual.card = v.m := rfl
        rw [this, Nat.cast_sub (by omega : 1 ≤ v.m)]
        push_cast; ring

theorem child_density_eq {u : Fin n} (hu : u ∈ v.residual) {S : Finset (Fin n)} (hS : S ∈ v.nbhds d u)
    (hm : 3 ≤ v.m) :
    IM.density (IM.completeHost (v.expose u S).m) (resSeq d (v.expose u S)) * (((v.m : ℝ) - 1) * ((v.m : ℝ) - 2)) =
      IM.density (IM.completeHost v.m) (resSeq d v) * ((v.m : ℝ) * ((v.m : ℝ) - 1)) - 2 * v.resDeg d u := by
  set c := v.expose u S
  have hcres : c.residual = v.residual.erase u := RegNode.residual_expose hu
  have hcm : c.m = v.m - 1 := by
    show c.residual.card = v.residual.card - 1
    rw [hcres, card_erase_of_mem hu]
  have hSc : S ⊆ v.cands d u := (mem_powersetCard.1 hS).1
  have hcR : ((c.m : ℝ) * ((c.m : ℝ) - 1)) = ((v.m : ℝ) - 1) * ((v.m : ℝ) - 2) := by
    rw [hcm, Nat.cast_sub (by omega : 1 ≤ v.m)]; push_cast; ring
  have hvR : 0 < (v.m : ℝ) * ((v.m : ℝ) - 1) := by
    have : (3 : ℝ) ≤ v.m := by exact_mod_cast hm
    nlinarith
  have hcR0 : 0 < ((v.m : ℝ) - 1) * ((v.m : ℝ) - 2) := by
    have : (3 : ℝ) ≤ v.m := by exact_mod_cast hm
    nlinarith
  rw [density_eq (by omega) (resSeq d c), hcR, div_mul_cancel₀ _ hcR0.ne', density_eq (by omega) (resSeq d v),
    div_mul_cancel₀ _ hvR.ne']
  have h1 : ∑ j, (resSeq d c j : ℝ) = ∑ i ∈ c.residual, (c.resDeg d i : ℝ) := by
    exact_mod_cast RowDom.sum_resSeq d c
  have h2 : ∑ j, (resSeq d v j : ℝ) = ∑ i ∈ v.residual, (v.resDeg d i : ℝ) := by
    exact_mod_cast RowDom.sum_resSeq d v
  rw [h1, h2, hcres]
  have h3 : ∀ i ∈ v.residual.erase u, (c.resDeg d i : ℝ) = v.resDeg d i - (if i ∈ S then 1 else 0) := by
    intro i hi
    have := RegNode.resDeg_expose (d := d) hu (mem_erase.1 hi).2 (mem_erase.1 hi).1 hSc
    have h' := congrArg (fun q : ℚ => (q : ℝ)) this
    push_cast at h'
    split_ifs at h' ⊢ <;> simpa using h'
  rw [sum_congr rfl h3, sum_sub_distrib, sum_ite_mem, ← add_sum_erase _ _ hu]
  have hSsub : v.residual.erase u ∩ S = S := inter_eq_right.2 (hSc.trans (filter_subset _ _))
  rw [hSsub, sum_const, nsmul_eq_mul, mul_one, (mem_powersetCard.1 hS).2]
  ring

theorem child_density_ge {u : Fin n} (hu : u ∈ v.residual) {S : Finset (Fin n)} (hS : S ∈ v.nbhds d u)
    (hm : 3 ≤ v.m) {C : ℝ} (ht : IM.Tame C (resSeq d v)) (hmC : 4 * Real.exp (2 * C) ≤ v.m)
    (hlam0' : 0 ≤ IM.density (IM.completeHost v.m) (resSeq d v)) :
    IM.density (IM.completeHost v.m) (resSeq d v) / 2 ≤
      IM.density (IM.completeHost (v.expose u S).m) (resSeq d (v.expose u S)) := by
  have heq := child_density_eq hu hS hm
  have hy := resDeg_le (by omega) ht hu
  set lam := IM.density (IM.completeHost v.m) (resSeq d v)
  set lc := IM.density (IM.completeHost (v.expose u S).m) (resSeq d (v.expose u S))
  have hm3 : (3 : ℝ) ≤ v.m := by exact_mod_cast hm
  have hD : 0 < ((v.m : ℝ) - 1) * ((v.m : ℝ) - 2) := by nlinarith
  have hkey : lam / 2 * (((v.m : ℝ) - 1) * ((v.m : ℝ) - 2)) ≤ lc * (((v.m : ℝ) - 1) * ((v.m : ℝ) - 2)) := by
    rw [heq]
    have h1 : 2 * (v.resDeg d u : ℝ) ≤ 2 * (Real.exp (2 * C) * lam * ((v.m : ℝ) - 1)) := by linarith
    have h2 : Real.exp (2 * C) * lam * ((v.m : ℝ) - 1) * 4 ≤ (v.m : ℝ) * lam * ((v.m : ℝ) - 1) := by
      have := mul_le_mul_of_nonneg_right hmC (mul_nonneg hlam0' (by linarith : (0 : ℝ) ≤ (v.m : ℝ) - 1))
      nlinarith
    nlinarith
  exact le_of_mul_le_mul_right hkey hD

theorem node_weights (hm : 2 ≤ v.m) {C : ℝ} (ht : IM.Tame C (resSeq d v))
    (hlam0' : 0 ≤ IM.density (IM.completeHost v.m) (resSeq d v)) (hlam1' : IM.density (IM.completeHost v.m) (resSeq d v) ≤ 1)
    {j k : Fin n} (hj : j ∈ v.residual) (hk : k ∈ v.residual) (x : ℝ) (hx : |x - (betaAt d v j + betaAt d v k)| ≤ 2) :
    Real.exp (-(4 + 4 * C)) * IM.bigLambda (IM.completeHost v.m) (resSeq d v) ≤ IM.logisticDeriv x ∧
      IM.logisticDeriv x ≤ Real.exp (4 + 4 * C) * IM.bigLambda (IM.completeHost v.m) (resSeq d v) := by
  obtain ⟨p1, p2, p3, p4⟩ := node_pair hm ht hj hk
  have hnear := IM.logisticDeriv_near (betaAt d v j + betaAt d v k) x hx
  set lam := IM.density (IM.completeHost v.m) (resSeq d v)
  set p := pEdge d v j k
  have hpdef : IM.logistic (betaAt d v j + betaAt d v k) = p := rfl
  rw [hpdef] at hnear
  have hq0 : 0 ≤ 1 - lam := by linarith
  have he1 : Real.exp (-(4 + 4 * C)) = Real.exp (-4) * (Real.exp (-(2 * C)) * Real.exp (-(2 * C))) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have he2 : Real.exp (4 + 4 * C) = Real.exp 4 * (Real.exp (2 * C) * Real.exp (2 * C)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  unfold IM.bigLambda
  have hlow : Real.exp (-(2 * C)) * lam * (Real.exp (-(2 * C)) * (1 - lam)) ≤ p * (1 - p) :=
    mul_le_mul p1 p3 (by positivity) (by linarith [mul_nonneg (Real.exp_pos (-(2 * C))).le hlam0'])
  have hhigh : p * (1 - p) ≤ Real.exp (2 * C) * lam * (Real.exp (2 * C) * (1 - lam)) :=
    mul_le_mul p2 p4 (by linarith [mul_nonneg (Real.exp_pos (-(2 * C))).le hq0]) (by positivity)
  constructor
  · calc Real.exp (-(4 + 4 * C)) * (lam * (1 - lam))
        = Real.exp (-4) * (Real.exp (-(2 * C)) * lam * (Real.exp (-(2 * C)) * (1 - lam))) := by rw [he1]; ring
      _ ≤ Real.exp (-4) * (p * (1 - p)) := mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
      _ ≤ IM.logisticDeriv x := hnear.1
  · calc IM.logisticDeriv x ≤ Real.exp 4 * (p * (1 - p)) := hnear.2
      _ ≤ Real.exp 4 * (Real.exp (2 * C) * lam * (Real.exp (2 * C) * (1 - lam))) :=
          mul_le_mul_of_nonneg_left hhigh (Real.exp_pos _).le
      _ = Real.exp (4 + 4 * C) * (lam * (1 - lam)) := by rw [he2]; ring

end Facts

/-! ### Constants -/

theorem tilt_consts (m lam B σ Ξ c A E y : ℝ) (hm : 8 ≤ m) (hlam0 : 0 < lam) (hlam : lam ≤ 3 / 5) (hB : 0 < B)
    (hΛ : B * m ^ (σ - 1) ≤ lam * (1 - lam)) (hA : 2 * A / B < m ^ σ) (hAΞ : Ξ ≤ A) (hAc : 2 * c ≤ A)
    (hΞ0 : 0 ≤ Ξ) (hc0 : 0 ≤ c) (hE : 0 < E) (hy : y ≤ E * lam * (m - 1)) (hy0 : 0 ≤ y) :
    Ξ / ((m - 2) * (lam * (1 - lam))) < 1 ∧ 2 * c / (lam * (m - 1)) < 1 ∧
      y * (2 * (Ξ / ((m - 2) * (lam * (1 - lam)))) + 2 * c / (lam * (m - 1))) ≤ 10 * Ξ * E + 2 * c * E := by
  have hm0 : 0 < m := by linarith
  have hq : 2 / 5 ≤ 1 - lam := by linarith
  have hΛ0 : 0 < lam * (1 - lam) := mul_pos hlam0 (by linarith)
  have hpow : m ^ (σ - 1) = m ^ σ / m := Real.rpow_sub_one hm0.ne' σ
  have hmσ : 0 < m ^ σ := Real.rpow_pos_of_pos hm0 σ
  have hD1 : A < (m - 2) * (lam * (1 - lam)) := by
    have h1 : (m - 2) * (B * (m ^ σ / m)) ≤ (m - 2) * (lam * (1 - lam)) := by
      rw [← hpow]; exact mul_le_mul_of_nonneg_left hΛ (by linarith)
    have h2 : B / 2 * m ^ σ ≤ (m - 2) * (B * (m ^ σ / m)) := by
      rw [show (m - 2) * (B * (m ^ σ / m)) = B * m ^ σ * ((m - 2) / m) by field_simp]
      have : 1 / 2 ≤ (m - 2) / m := by rw [le_div_iff₀ hm0]; linarith
      have h6 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ B * m ^ σ)
      linarith
    have h3 : A < B / 2 * m ^ σ := by
      have h4 := (div_lt_iff₀ hB).1 hA
      have h5 : B / 2 * m ^ σ = m ^ σ * B / 2 := by ring
      rw [h5]; linarith
    linarith
  have hD2 : (m - 2) * (lam * (1 - lam)) ≤ lam * (m - 1) := by nlinarith
  have hD0 : 0 < (m - 2) * (lam * (1 - lam)) := mul_pos (by linarith) hΛ0
  have hL0 : 0 < lam * (m - 1) := by nlinarith
  refine ⟨(div_lt_one hD0).2 (by linarith), (div_lt_one hL0).2 (by linarith), ?_⟩
  have e1 : y * (2 * (Ξ / ((m - 2) * (lam * (1 - lam))))) ≤ 10 * Ξ * E := by
    rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ hD0]
    have h1 : y * (2 * Ξ) ≤ E * lam * (m - 1) * (2 * Ξ) := mul_le_mul_of_nonneg_right hy (by positivity)
    have h2 : E * lam * (m - 1) * (2 * Ξ) ≤ 10 * Ξ * E * ((m - 2) * (lam * (1 - lam))) := by
      have : (m - 1) ≤ 5 * ((m - 2) * (1 - lam)) := by nlinarith
      have h3 : 0 ≤ 2 * Ξ * E * lam := by positivity
      nlinarith
    linarith
  have e2 : y * (2 * c / (lam * (m - 1))) ≤ 2 * c * E := by
    rw [mul_div_assoc', div_le_iff₀ hL0]
    have := mul_le_mul_of_nonneg_right hy (by positivity : (0 : ℝ) ≤ 2 * c)
    nlinarith
  nlinarith

/-! ### TILT -/

open FullParams in
/-- **TILT (II.6)**, from SWAP (ii), MV and uniqueness. -/
theorem tilt_main (σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∃ K₃ : ℝ, ∀ n d (v : RegNode n), v.Consistent d → m₀ ≤ v.m → IM.IIone σ B C (resSeq d v) →
      ∀ u ∈ v.residual, (∀ S ∈ v.nbhds d u, IM.IIone σ B C (resSeq d (v.expose u S))) →
        ∀ S ∈ v.nbhds d u,
          (((v.expose u S).completions d).card : ℝ) ≤ Real.exp K₃ * qBeta d v u S * (v.completions d).card := by
  obtain ⟨m₀s, c₁, hSW⟩ := IM.swap_asymp σ B C hσ0 hσ1 hB hC
  set Ξ := IM.xi (Real.exp (-(8 + 8 * C))) * Real.exp (4 + 4 * C) with hΞ
  set c := |c₁| with hc
  set A := max Ξ (2 * c) with hA
  set E := Real.exp (2 * C) with hE
  have hΞ0 : 0 ≤ Ξ := by rw [hΞ]; unfold IM.xi; positivity
  refine ⟨max (max 8 (m₀s + 1)) (max ⌈4 * E⌉₊ (⌈(2 * A / B) ^ (1 / σ)⌉₊ + 1)), 10 * Ξ * E + 2 * c * E, ?_⟩
  intro n d v hv hm hII u hu hch
  -- sizes
  have hm8 : 8 ≤ v.m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hms : m₀s ≤ v.m - 1 := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm; omega
  have hmE : 4 * E ≤ v.m := by
    have h1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hmσ : 2 * A / B < (v.m : ℝ) ^ σ := by
    have h1 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    have hA0 : 0 ≤ 2 * A / B := div_nonneg (by positivity) hB.le
    have h2 : (2 * A / B) ^ (1 / σ) < (v.m : ℝ) := by
      have := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h1
      exact (Nat.le_ceil _).trans_lt (by exact_mod_cast this)
    have h3 := Real.rpow_lt_rpow (Real.rpow_nonneg hA0 _) h2 hσ0
    rwa [← Real.rpow_mul hA0, one_div_mul_cancel hσ0.ne', Real.rpow_one] at h3
  have hm2 : 2 ≤ v.m := by omega
  have hmR : (8 : ℝ) ≤ v.m := by exact_mod_cast hm8
  -- density facts
  obtain ⟨-, htame, hden, hΛ⟩ := hII
  set lam := IM.density (IM.completeHost v.m) (resSeq d v) with hlamdef
  have hlam0 : 0 ≤ lam := div_nonneg (sum_nonneg fun j _ => Nat.cast_nonneg _) (sum_nonneg fun j _ => Nat.cast_nonneg _)
  have hBm : 0 < B * (v.m : ℝ) ^ (σ - 1) := mul_pos hB (Real.rpow_pos_of_pos (by linarith) _)
  have hΛpos : 0 < lam * (1 - lam) := lt_of_lt_of_le hBm hΛ
  have hlampos : 0 < lam := by
    rcases hlam0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hΛpos; simp at hΛpos
  have hy := resDeg_le hm2 htame hu
  obtain ⟨hρ1, ht1, hK⟩ := tilt_consts (v.m) lam B σ Ξ c A E (v.resDeg d u) hmR hlampos hden hB hΛ hmσ
    (le_max_left _ _) (le_max_right _ _) hΞ0 (abs_nonneg _) (Real.exp_pos _) hy (Nat.cast_nonneg _)
  set ρ := Ξ / (((v.m : ℝ) - 2) * (lam * (1 - lam))) with hρ
  set t := 2 * c / (lam * ((v.m : ℝ) - 1)) with ht
  have hρ0 : 0 ≤ ρ := div_nonneg hΞ0 (mul_nonneg (by linarith) hΛpos.le)
  have ht0 : 0 ≤ t := div_nonneg (by positivity) (mul_nonneg hlam0 (by linarith))
  -- MV at every exposure
  set wlo := Real.exp (-(4 + 4 * C)) * IM.bigLambda (IM.completeHost v.m) (resSeq d v) with hwlo
  set whi := Real.exp (4 + 4 * C) * IM.bigLambda (IM.completeHost v.m) (resSeq d v) with hwhi
  have hΛeq : IM.bigLambda (IM.completeHost v.m) (resSeq d v) = lam * (1 - lam) := rfl
  have hwlo0 : 0 < wlo := by rw [hwlo, hΛeq]; positivity
  have hratio : wlo / whi = Real.exp (-(8 + 8 * C)) := by
    rw [hwlo, hwhi, hΛeq, mul_div_mul_right _ _ hΛpos.ne', ← Real.exp_sub]; ring_nf
  have hρeq : IM.xi (wlo / whi) / (((v.m : ℝ) - 2) * wlo) = ρ := by
    rw [hratio, hρ, hΞ, hwlo, hΛeq, Real.exp_neg (4 + 4 * C)]
    have he : 0 < Real.exp (4 + 4 * C) := Real.exp_pos _
    have hm2' : ((v.m : ℝ) - 2) ≠ 0 := by linarith
    field_simp
  have hw : ∀ j ∈ v.residual, ∀ k ∈ v.residual, j ≠ k → ∀ x, |x - (betaAt d v j + betaAt d v k)| ≤ 2 →
      wlo ≤ IM.logisticDeriv x ∧ IM.logisticDeriv x ≤ whi := fun j hj k hk _ x hx =>
    node_weights hm2 htame hlam0 (by linarith) hj hk x hx
  have hβ : ∀ S ∈ v.nbhds d u, ∀ j ∈ v.residual.erase u, |betaAt d (v.expose u S) j - betaAt d v j| ≤ ρ := by
    intro S hS
    have := child_beta htame.1 hu (mem_powersetCard.1 hS).1 (by omega) wlo whi hwlo0 hw (by rw [hρeq]; exact hρ1)
    rwa [hρeq] at this
  -- SWAP's error at every child is at most `t`
  have htc : ∀ S ∈ v.nbhds d u, c₁ / (IM.density (IM.completeHost (v.expose u S).m) (resSeq d (v.expose u S)) *
      (v.expose u S).m) ≤ t := by
    intro S hS
    have hdc := child_density_ge hu hS (by omega) htame hmE hlam0
    have hcm : ((v.expose u S).m : ℝ) = (v.m : ℝ) - 1 := by
      have : (v.expose u S).m = v.m - 1 := by
        show (v.expose u S).residual.card = v.residual.card - 1
        rw [RegNode.residual_expose hu, card_erase_of_mem hu]
      rw [this, Nat.cast_sub (by omega : 1 ≤ v.m), Nat.cast_one]
    rw [hcm]
    set dc := IM.density (IM.completeHost (v.expose u S).m) (resSeq d (v.expose u S))
    have hdc0 : 0 < dc := lt_of_lt_of_le (by linarith) hdc
    have hm1 : (0 : ℝ) < (v.m : ℝ) - 1 := by linarith
    calc c₁ / (dc * ((v.m : ℝ) - 1)) ≤ c / (dc * ((v.m : ℝ) - 1)) :=
          div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ c / (lam / 2 * ((v.m : ℝ) - 1)) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (mul_le_mul_of_nonneg_right hdc hm1.le)
      _ = t := by rw [ht]; field_simp
  -- one swap
  have hswap : ∀ S ∈ v.nbhds d u, ∀ a ∈ S, ∀ b ∈ v.cands d u, b ∉ S →
      (((v.expose u (insert b (S.erase a))).completions d).card : ℝ) ≤
        Real.exp (betaAt d v b - betaAt d v a + (2 * ρ + t)) * ((v.expose u S).completions d).card := by
    intro S hS a ha b hb hbS
    have hcm : m₀s ≤ (v.expose u S).m := by
      have : (v.expose u S).m = v.m - 1 := by
        show (v.expose u S).residual.card = v.residual.card - 1
        rw [RegNode.residual_expose hu, card_erase_of_mem hu]
      omega
    have h := swap_step hv hu hS ha hb hbS σ B C c₁ ρ t (hSW _ hcm) (hch S hS)
      (hch _ (swap_mem hS ha hb hbS)) (hβ S hS) (htc S hS) ht1
    rwa [show betaAt d v b - betaAt d v a + 2 * ρ + t = betaAt d v b - betaAt d v a + (2 * ρ + t) by ring] at h
  exact tilt_node hu (2 * ρ + t) _ (by positivity) hK hswap

end TiltAux

end RegularSampling
