/-
  The proposal machine, uniform branch: the conditional-Bernoulli loop with unit weights.

  * `cbX_ones`: with unit weights the bias at the head of `a :: rest` with `k` to choose is `k / (|rest| + 1)`;
  * `condBernoulli_ones_dist`: with unit weights the conditional-Bernoulli law is uniform on the `k`-subsets.
-/
import RegularSampling.Full.PropRS
import RegularSampling.Machine.RM.HLUni

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### Unit weights -/

section Ones

variable {α : Type} [DecidableEq α]

theorem esymm_ones (l : List α) (k : ℕ) :
    ((l.map (fun _ => (1 : ℝ)) : List ℝ) : Multiset ℝ).esymm k = (l.length.choose k : ℝ) := by
  unfold Multiset.esymm
  have h1 : ∀ t ∈ Multiset.powersetCard k ((l.map (fun _ => (1 : ℝ)) : List ℝ) : Multiset ℝ), t.prod = 1 := by
    intro t ht
    have hle := (Multiset.mem_powersetCard.1 ht).1
    have : ∀ x ∈ t, x = (1 : ℝ) := fun x hx => by
      have := Multiset.mem_of_le hle hx
      simp only [Multiset.mem_coe, List.mem_map] at this
      obtain ⟨_, _, rfl⟩ := this; rfl
    rw [Multiset.eq_replicate_of_mem this, Multiset.prod_replicate, one_pow]
  rw [Multiset.map_congr rfl h1, Multiset.map_const', Multiset.sum_replicate, Multiset.card_powersetCard,
    Multiset.coe_card, List.length_map, nsmul_eq_mul, mul_one]

theorem cbX_ones (a : α) (rest : List α) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ rest.length + 1) :
    cbX (fun _ => (1 : ℝ)) a rest k = (k : ℝ) / (rest.length + 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold cbX
  rw [esymm_ones, esymm_ones, List.length_cons, Nat.add_sub_cancel, one_mul]
  have hc := Nat.add_one_mul_choose_eq rest.length k'
  have hpos : (0 : ℝ) < ((rest.length + 1).choose (k' + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hr : (0 : ℝ) < (rest.length : ℝ) + 1 := by positivity
  rw [div_eq_div_iff hpos.ne' hr.ne']
  have : ((rest.length + 1 : ℕ) : ℝ) * (rest.length.choose k' : ℝ) =
      ((rest.length + 1).choose (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at this ⊢
  linarith

/-- **With unit weights the conditional-Bernoulli law is uniform on the `k`-subsets.** -/
theorem condBernoulli_ones_dist (l : List α) (hl : l.Nodup) (k : ℕ) (hk : k ≤ l.length) (c : ℕ) (S : Finset α) :
    (condBernoulli l (fun _ => (1 : ℝ)) k c).dist S = (uniform (l.toFinset.powersetCard k)).dist S := by
  have hne : (l.toFinset.powersetCard k).Nonempty := Finset.powersetCard_nonempty.2 (by
    rw [List.toFinset_card_of_nodup hl]; exact hk)
  rw [condBernoulli_dist l hl _ (fun _ => one_pos) k hk c S, uniform_dist _ hne]
  simp only [Finset.mem_powersetCard, Finset.card_powersetCard, List.toFinset_card_of_nodup hl]
  by_cases h : S ⊆ l.toFinset ∧ S.card = k
  · rw [if_pos h, if_pos h, Finset.prod_const_one, esymm_ones, one_div, ENNReal.ofReal_inv_of_pos (by
      exact_mod_cast Nat.choose_pos hk), ENNReal.ofReal_natCast]
  · rw [if_neg h, if_neg h]

end Ones

end

end FullParams

end RegularSampling
