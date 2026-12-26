/-
  The proposal's point mass on the machine: the `q` block's fraction (`FpQ`) at a node is `qpQ` with the machine
  weights (`qN_div_qD`).

  With the candidate positions `clL` and the residual vertex map `resR`: `k = y_u` (`qKv_node`), the product over `S`,
  `e_k` of the candidate weights and `|nbhds| = binom(|cands|, y_u)`; the common scale `bW` of the weights cancels.
-/
import RegularSampling.Full.PropGlue
import RegularSampling.Full.QpApx
import RegularSampling.Machine.RM.FpQ

namespace RegularSampling

namespace FullParams

open RM RM.Comp BaseNode Finset Num
open HL (qBit qKv qPv qEv qCv qEv_eq qCv_eq)

noncomputable section

variable {n : ℕ} (v : RegNode n) (d : ℕ)

theorem pv_inj : Function.Injective (pv v) := fun a b h =>
  Fin.cast_injective (mOf_enc v) ((ep_strictMono v).injective h)

/-- The machine weights (on positions) as vertex weights. -/
def wN (wt : ℕ → ℕ) : Fin n → ℕ := Function.extend (pv v) (fun p => wt p) (fun _ => 0)

theorem wN_pv (wt : ℕ → ℕ) (p : Fin (HL.mOf (encE v.E) n)) : wN v wt (pv v p) = wt p :=
  (pv_inj v).extend_apply _ _ p

theorem res_pv {j : Fin n} (hres : j ∈ v.residual) : ∃ p : Fin (HL.mOf (encE v.E) n), pv v p = j := by
  have hj' : j ∈ posL v := (mem_posL v).2 (Finset.mem_sdiff.1 hres).2
  obtain ⟨i, hi⟩ := List.mem_iff_get.1 hj'
  exact ⟨(i.cast (length_posL v)).cast (mOf_enc v).symm, by rw [← hi]; rfl⟩

theorem clF_val (u : Fin n) : (HL.clF n d (encE v.E) (encA v.A) u).map Fin.val = HL.clL n d (encE v.E) (encA v.A) u := by
  simp [HL.clF, List.map_pmap]

/-- A map over the candidate positions, read at the vertices. -/
theorem clL_map_eq {M : Type*} (u : Fin n) (g : ℕ → M) (h : Fin n → M)
    (hgh : ∀ p : Fin (HL.mOf (encE v.E) n), g p = h (pv v p)) :
    (HL.clL n d (encE v.E) (encA v.A) u).map g = ((v.cands d u).sort (· ≤ ·)).map h := by
  rw [← clF_val, ← clF_map v d u, List.map_map, List.map_map]
  exact List.map_congr_left fun p _ => hgh p

theorem sum_sort_eq {M : Type*} [AddCommMonoid M] (s : Finset (Fin n)) (f : Fin n → M) :
    ((s.sort (· ≤ ·)).map f).sum = ∑ j ∈ s, f j := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl

theorem prod_sort_eq {M : Type*} [CommMonoid M] (s : Finset (Fin n)) (f : Fin n → M) :
    ((s.sort (· ≤ ·)).map f).prod = ∏ j ∈ s, f j := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]; rfl

theorem qBit_node (S : Finset (Fin n)) (p : Fin (HL.mOf (encE v.E) n)) :
    qBit (HL.resR (encE v.E) n) (encE S) p = if pv v p ∈ S then 1 else 0 := by
  unfold qBit
  rw [← pv_val, encE_bit]
  split_ifs with h <;> simp [h]

section Node

variable {u : Fin n} {S : Finset (Fin n)} (hS : S ∈ v.nbhds d u) (wt : ℕ → ℕ)
include hS

/-- The machine's `k` is `y_u`. -/
theorem qKv_node : qKv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) (encE S) = v.resDeg d u := by
  obtain ⟨hSc, hk⟩ := Finset.mem_powersetCard.1 hS
  unfold qKv
  rw [clL_map_eq v d u _ (fun j => if j ∈ S then 1 else 0) (qBit_node v S), sum_sort_eq, Finset.sum_boole,
    Nat.cast_id, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hSc, hk]

theorem qPv_node : qPv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) wt (encE S) =
    ∏ j ∈ S, wN v wt j := by
  obtain ⟨hSc, -⟩ := Finset.mem_powersetCard.1 hS
  unfold qPv
  rw [clL_map_eq v d u _ (fun j => if j ∈ S then wN v wt j else 1) (fun p => by
    rw [qBit_node v S p, wN_pv]; split_ifs <;> simp_all), prod_sort_eq, Finset.prod_ite_mem,
    Finset.inter_eq_right.2 hSc]

theorem qEv_node : qEv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) wt (encE S) =
    ((v.cands d u).val.map (wN v wt)).esymm (v.resDeg d u) := by
  have hl : (HL.clL n d (encE v.E) (encA v.A) u).length = (v.cands d u).card := by
    rw [← clF_val, List.length_map, clF_length_enc]
  have hk := qKv_node v d hS
  have hkl : qKv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) (encE S) ≤
      (HL.clL n d (encE v.E) (encA v.A) u).length := by
    obtain ⟨hSc, hk'⟩ := Finset.mem_powersetCard.1 hS
    rw [hk, hl, ← hk']; exact Finset.card_le_card hSc
  rw [qEv_eq _ _ _ _ hkl, hk, clL_map_eq v d u wt (wN v wt) (fun p => (wN_pv v wt p).symm), ← Multiset.map_coe,
    Finset.sort_eq]

theorem qCv_node : qCv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) (encE S) =
    (v.nbhds d u).card := by
  have hl : (HL.clL n d (encE v.E) (encA v.A) u).length = (v.cands d u).card := by
    rw [← clF_val, List.length_map, clF_length_enc]
  have hk := qKv_node v d hS
  have hkl : qKv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) (encE S) ≤
      (HL.clL n d (encE v.E) (encA v.A) u).length := by
    obtain ⟨hSc, hk'⟩ := Finset.mem_powersetCard.1 hS
    rw [hk, hl, ← hk']; exact Finset.card_le_card hSc
  rw [qCv_eq _ _ _ hkl, hk, hl, RegNode.nbhds, Finset.card_powersetCard]

/-- **The `q` block's fraction is `qpQ`** with the vertex weights `wN / bW`. -/
theorem qN_div_qD (hwt : ∀ p : Fin (HL.mOf (encE v.E) n), 0 < wt p) {bW : ℕ} (hbW : 0 < bW) :
    ((HL.qNv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) wt (encE S) : ℚ) /
      HL.qDv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) wt (encE S)) =
      qpQ d v (fun j => (wN v wt j : ℚ) / bW) u S := by
  classical
  obtain ⟨hSc, hk⟩ := Finset.mem_powersetCard.1 hS
  set k := v.resDeg d u with hkdef
  have hkc : k ≤ (v.cands d u).card := hk ▸ Finset.card_le_card hSc
  -- the weights on the candidates are positive
  have hwc : ∀ j ∈ v.cands d u, 0 < wN v wt j := by
    intro j hj
    have hres : j ∈ v.residual := (Finset.mem_of_mem_erase (Finset.mem_filter.1 hj).1)
    obtain ⟨a, rfl⟩ : ∃ a : Fin v.m, ep v a = j := by
      have hj' : j ∈ posL v := (mem_posL v).2 (Finset.mem_sdiff.1 hres).2
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hj'
      exact ⟨i.cast (length_posL v), by rw [← hi]; rfl⟩
    have : ep v a = pv v (a.cast (mOf_enc v).symm) := by simp [pv]
    rw [this, wN_pv]; exact hwt _
  have hE : 0 < ((v.cands d u).val.map (wN v wt)).esymm k := by
    rw [Finset.esymm_map_val]
    exact Finset.sum_pos (fun t ht => Finset.prod_pos fun i hi => hwc i ((Finset.mem_powersetCard.1 ht).1 hi))
      (Finset.powersetCard_nonempty.2 hkc)
  have hC : 0 < (v.nbhds d u).card := Finset.card_pos.2 ⟨S, hS⟩
  have hb : (bW : ℚ) ≠ 0 := by exact_mod_cast hbW.ne'
  unfold HL.qNv HL.qDv qpQ
  rw [qPv_node v d hS, qEv_node v d hS, qCv_node v d hS, ← hkdef]
  have e1 : ∏ j ∈ S, ((wN v wt j : ℚ) / bW) = (∏ j ∈ S, (wN v wt j : ℚ)) / (bW : ℚ) ^ k := by
    rw [Finset.prod_div_distrib, Finset.prod_const, hk]
  have e2 : ((v.cands d u).val.map fun j => (wN v wt j : ℚ) / bW).esymm k =
      (((v.cands d u).val.map (wN v wt)).esymm k : ℚ) / (bW : ℚ) ^ k := by
    rw [Finset.esymm_map_val, Finset.esymm_map_val, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, (Finset.mem_powersetCard.1 ht).2, Nat.cast_prod]
  rw [e1, e2]
  have hE' : (((v.cands d u).val.map (wN v wt)).esymm k : ℚ) ≠ 0 := by exact_mod_cast hE.ne'
  have hC' : ((v.nbhds d u).card : ℚ) ≠ 0 := by exact_mod_cast hC.ne'
  have hbk : (bW : ℚ) ^ k ≠ 0 := pow_ne_zero _ hb
  push_cast
  field_simp

/-- **The `q` block's error**: with weights within `η` of `e^{β*}`, `q̃(S)` is within `2 y_u η` of `q(S)`. -/
theorem q_lerr (hwt : ∀ p : Fin (HL.mOf (encE v.E) n), 0 < wt p) {bW : ℕ} (hbW : 0 < bW) {η : ℝ}
    (hη : ∀ p : Fin (HL.mOf (encE v.E) n),
      lerr ((wt p : ℝ) / bW) (Real.exp (IM.betaStar (HL.yOf n d (encE v.E) (encA v.A)) p)) ≤ η) :
    0 < ((HL.qNv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) wt (encE S) : ℝ) /
      HL.qDv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) wt (encE S)) ∧
    lerr ((HL.qNv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) wt (encE S) : ℝ) /
      HL.qDv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) wt (encE S)) (qp d v u S) ≤
      2 * (v.resDeg d u) * η := by
  have e : ((HL.qNv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) wt (encE S) : ℝ) /
      HL.qDv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) wt (encE S)) =
      ((qpQ d v (fun j => (wN v wt j : ℚ) / bW) u S : ℚ) : ℝ) := by
    rw [← qN_div_qD v d hS wt hwt hbW]; push_cast; rfl
  rw [e]
  have hres : ∀ j ∈ v.cands d u, j ∈ v.residual := fun j hj => Finset.mem_of_mem_erase (Finset.mem_filter.1 hj).1
  refine qpQ_lerr d v _ u S hS (fun j hj => ?_) (fun j hj => ?_)
  · obtain ⟨p, rfl⟩ := res_pv v (hres j hj)
    rw [wN_pv]; have := hwt p; positivity
  · obtain ⟨p, rfl⟩ := res_pv v (hres j hj)
    rw [wN_pv, weight_pv]; push_cast; exact hη p

end Node

end

end FullParams

end RegularSampling
