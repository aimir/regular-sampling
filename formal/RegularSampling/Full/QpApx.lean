/-
  Certified numerics: the proposal's point masses `q(S)` from approximate weights.

  `qpQ w u S = (19/20) ∏_{S} w / e_k(w|cands) + (1/20)/|nbhds|` with rational weights `w`. If every weight is
  within log-error `η` of `e^{β*_j}`, then `q̃(S)` is within `2kη` of `q(S)` (`qpQ_lerr`), `k = y_u`.
-/
import RegularSampling.Full.Algorithm
import RegularSampling.Analysis.FpApx

namespace RegularSampling

namespace FullParams

open Finset Num

variable {n : ℕ} (d : ℕ) (v : RegNode n)

/-- The proposal mass from rational weights. -/
def qpQ (w : Fin n → ℚ) (u : Fin n) (S : Finset (Fin n)) : ℚ :=
  19 / 20 * ((∏ j ∈ S, w j) / ((v.cands d u).val.map w).esymm (v.resDeg d u)) +
    1 / 20 / ((v.nbhds d u).card : ℚ)

theorem lerr_add_pos {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : lerr (a + c) (b + c) ≤ lerr a b := by
  have e1 : a + c = c * (1 + a / c) := by field_simp; ring
  have e2 : b + c = c * (1 + b / c) := by field_simp; ring
  rw [e1, e2]
  refine (lerr_mul hc hc (by positivity) (by positivity)).trans ?_
  rw [lerr_self, zero_add]
  refine (lerr_one_add (by positivity) (by positivity)).trans ?_
  refine (lerr_div ha hb hc hc).trans ?_
  rw [lerr_self, add_zero]

theorem lerr_const_mul {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : lerr (c * a) (c * b) = lerr a b := by
  unfold lerr; rw [Real.log_mul hc.ne' ha.ne', Real.log_mul hc.ne' hb.ne']; ring_nf

theorem weight_pos (j : Fin n) : 0 < weight d v j := Real.exp_pos _

theorem qpQ_lerr (w : Fin n → ℚ) (u : Fin n) (S : Finset (Fin n)) (hS : S ∈ v.nbhds d u)
    (hw : ∀ j ∈ v.cands d u, 0 < w j) {η : ℝ}
    (hη : ∀ j ∈ v.cands d u, lerr (w j : ℝ) (weight d v j) ≤ η) :
    0 < (qpQ d v w u S : ℝ) ∧ lerr (qpQ d v w u S : ℝ) (qp d v u S) ≤ 2 * (v.resDeg d u) * η := by
  classical
  obtain ⟨hSc, hk⟩ := Finset.mem_powersetCard.1 hS
  have hkc : v.resDeg d u ≤ (v.cands d u).card := hk ▸ Finset.card_le_card hSc
  have hnb : (0 : ℝ) < (v.nbhds d u).card := by exact_mod_cast Finset.card_pos.2 ⟨S, hS⟩
  have hwr : ∀ j ∈ v.cands d u, (0 : ℝ) < (w j : ℝ) := fun j hj => by exact_mod_cast hw j hj
  set k := v.resDeg d u
  have hEw : (0 : ℝ) < ∑ t ∈ (v.cands d u).powersetCard k, ∏ i ∈ t, (w i : ℝ) := by
    refine Finset.sum_pos (fun t ht => Finset.prod_pos fun i hi => hwr i ((Finset.mem_powersetCard.1 ht).1 hi)) ?_
    exact Finset.powersetCard_nonempty.2 hkc
  have hEg : (0 : ℝ) < ∑ t ∈ (v.cands d u).powersetCard k, ∏ i ∈ t, weight d v i :=
    Finset.sum_pos (fun t _ => Finset.prod_pos fun i _ => weight_pos d v i) (Finset.powersetCard_nonempty.2 hkc)
  have hPw : (0 : ℝ) < ∏ j ∈ S, (w j : ℝ) := Finset.prod_pos fun j hj => hwr j (hSc hj)
  have hPg : (0 : ℝ) < ∏ j ∈ S, weight d v j := Finset.prod_pos fun j _ => weight_pos d v j
  have hq : (qpQ d v w u S : ℝ) = 19 / 20 * ((∏ j ∈ S, (w j : ℝ)) /
      ∑ t ∈ (v.cands d u).powersetCard k, ∏ i ∈ t, (w i : ℝ)) + 1 / 20 / ((v.nbhds d u).card : ℝ) := by
    unfold qpQ; rw [Finset.esymm_map_val]; push_cast; rfl
  have hp : qp d v u S = 19 / 20 * ((∏ j ∈ S, weight d v j) /
      ∑ t ∈ (v.cands d u).powersetCard k, ∏ i ∈ t, weight d v i) + 1 / 20 / ((v.nbhds d u).card : ℝ) := by
    unfold qp; rw [if_pos hS, ← Multiset.map_coe, Finset.sort_eq, Finset.esymm_map_val]
  rw [hq, hp]
  refine ⟨by positivity, ?_⟩
  refine (lerr_add_pos (by positivity) (by positivity) (by positivity)).trans ?_
  rw [lerr_const_mul (by positivity) (by positivity) (by norm_num)]
  refine (lerr_div hPw hPg hEw hEg).trans ?_
  have h1 : lerr (∏ j ∈ S, (w j : ℝ)) (∏ j ∈ S, weight d v j) ≤ k * η := by
    refine (lerr_prod S _ _ (fun j hj => hwr j (hSc hj)) (fun j _ => weight_pos d v j)).trans ?_
    calc ∑ j ∈ S, lerr (w j : ℝ) (weight d v j) ≤ ∑ _j ∈ S, η := Finset.sum_le_sum fun j hj => hη j (hSc hj)
      _ = k * η := by rw [Finset.sum_const, nsmul_eq_mul, hk]
  have h2 := lerr_esymm (v.cands d u) (fun j => (w j : ℝ)) (weight d v) hwr (fun j _ => weight_pos d v j) η hη k hkc
  rw [Finset.esymm_map_val, Finset.esymm_map_val] at h2
  linarith

end FullParams

end RegularSampling
