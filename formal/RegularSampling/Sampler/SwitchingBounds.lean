/-
  Lower bounds on the success probability of an f/b-rejection switching sampler (used for FB-SUCC′):
  * `sigma_ge`: the visit probability `σ(t′)` is at least its initial term plus the contribution of any set of
    predecessor strata;
  * `card_mul_le`: double counting of switchings, `|X_t| f_min ≤ |X_{t′}| b_max` when every switching from stratum
    `t` lands in stratum `t′`.
-/
import RegularSampling.Sampler.Switching

namespace RegularSampling

namespace SwitchSystem

variable {X ζ τ : Type} (S : SwitchSystem X ζ τ)

open Classical in
/-- **`σ(t′)` from below**, by any set `T` of its predecessor strata. -/
theorem sigma_ge (t' : τ) (T : Finset τ)
    (hT : T ⊆ S.strata.filter fun t => S.rank t' < S.rank t ∧ S.final t = false) :
    (if S.initial t' then 1 / (S.states.card : ℚ) else 0) + ∑ t ∈ T, S.sigma t * S.blo t t' / S.fbar t ≤
      S.sigma t' := by
  conv_rhs => rw [sigma]
  gcongr
  rw [Finset.sum_attach _ (fun t => S.sigma t * S.blo t t' / S.fbar t)]
  exact Finset.sum_le_sum_of_subset_of_nonneg hT fun t _ _ =>
    div_nonneg (mul_nonneg (S.sigma_nonneg t) (by positivity)) (by positivity)

open Classical in
/-- **Double counting of switchings.** If every switching from stratum `t` lands in a state of stratum `t′`, every
state of `t` has at least `f_min` valid slots, and every state of `t′` is reached by at most `b_max` switchings from
`t`, then `|X_t| f_min ≤ |X_{t′}| b_max`. -/
theorem card_mul_le (t t' : τ) (fmin bmax : ℕ)
    (hmove : ∀ x ∈ S.states, S.stratum x = t → ∀ z ∈ S.slots x, ∀ x', S.move x z = some x' →
      x' ∈ S.states ∧ S.stratum x' = t')
    (hf : ∀ x ∈ S.states, S.stratum x = t → fmin ≤ ((S.slots x).filter fun z => (S.move x z).isSome).card)
    (hb : ∀ x' ∈ S.states, S.stratum x' = t' → S.bcount t x' ≤ bmax) :
    (S.states.filter fun x => S.stratum x = t).card * fmin ≤
      (S.states.filter fun x => S.stratum x = t').card * bmax := by
  set P := (S.states.sigma fun x => S.slots x).filter fun p => S.stratum p.1 = t ∧ (S.move p.1 p.2).isSome
  -- forward: `Σ_{x ∈ X_t} #valid slots`
  have hfwd : (S.states.filter fun x => S.stratum x = t).card * fmin ≤ P.card := by
    have hP : P = (S.states.filter fun x => S.stratum x = t).sigma
        (fun x => (S.slots x).filter fun z => (S.move x z).isSome) := by
      ext ⟨x, z⟩
      simp only [P, Finset.mem_filter, Finset.mem_sigma]
      tauto
    rw [hP, Finset.card_sigma, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun x hx => hf x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2
  -- backward: the switchings, grouped by the state they land on
  have hbwd : P.card ≤ ∑ x' ∈ S.states.filter (fun x => S.stratum x = t'), S.bcount t x' := by
    have hsub : P ⊆ (S.states.filter fun x => S.stratum x = t').biUnion fun x' =>
        (S.states.sigma fun x => S.slots x).filter fun p => S.stratum p.1 = t ∧ S.move p.1 p.2 = some x' := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_sigma] at hp
      obtain ⟨⟨hx, hz⟩, hst, hsome⟩ := hp
      obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨hx's, hx't⟩ := hmove p.1 hx hst p.2 hz x' hx'
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_sigma]
      exact ⟨x', ⟨hx's, hx't⟩, ⟨hx, hz⟩, hst, hx'⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc _ ≤ P.card := hfwd
    _ ≤ _ := hbwd
    _ ≤ ∑ _x' ∈ S.states.filter (fun x => S.stratum x = t'), bmax :=
      Finset.sum_le_sum fun x' hx' => hb x' (Finset.mem_filter.1 hx').1 (Finset.mem_filter.1 hx').2
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

end SwitchSystem

end RegularSampling
