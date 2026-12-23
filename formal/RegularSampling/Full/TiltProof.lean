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

end TiltAux

end RegularSampling
