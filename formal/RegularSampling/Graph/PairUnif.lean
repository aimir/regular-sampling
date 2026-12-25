/-
  The pairings of a degree sequence through the decoding of `PairDecode`: there are `npair M` of them (none for odd
  `M`), and `pidx` indexes them by `[0, npair M)` so that decoding the index gives the pairing back.
-/
import RegularSampling.Graph.Pairing
import RegularSampling.Graph.PairDecode

namespace RegularSampling

namespace PairDec

/-- Removing a pair from a completion. -/
theorem pairsOn_erase {S : Finset ℕ} {π σ : ℕ → ℕ} (hσ : PairsOn S π σ) {p : ℕ} (hp : p ∈ S) :
    PairsOn ((S.erase p).erase (σ p)) (Function.update (Function.update π p (σ p)) (σ p) p) σ := by
  have hqS : σ p ∈ S := (hσ.2 p hp).1
  have hqp : σ p ≠ p := (hσ.2 p hp).2.1
  have hσq : σ (σ p) = p := (hσ.2 p hp).2.2
  have hmem : ∀ t, t ∈ (S.erase p).erase (σ p) ↔ t ∈ S ∧ t ≠ p ∧ t ≠ σ p := fun t => by
    simp only [Finset.mem_erase]; tauto
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · by_cases htq : t = σ p
    · rw [htq, Function.update_self]; exact hσq
    by_cases htp : t = p
    · rw [htp, Function.update_of_ne hqp.symm, Function.update_self]
    rw [Function.update_of_ne htq, Function.update_of_ne htp]
    exact hσ.1 t (fun h => ht (by rw [hmem]; exact ⟨h, htp, htq⟩))
  · rw [hmem] at ht
    obtain ⟨htS, htp, htq⟩ := ht
    obtain ⟨h1, h2, h3⟩ := hσ.2 t htS
    refine ⟨?_, h2, h3⟩
    rw [hmem]
    refine ⟨h1, fun h => htq ?_, fun h => htp ?_⟩
    · rw [← h3, h]
    · rw [← h3, h, hσq]

/-- Only even sets have pairings. -/
theorem pairsOn_even : ∀ (k : ℕ) (S : Finset ℕ) (π σ : ℕ → ℕ), S.card = k → PairsOn S π σ → Even k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro S π σ hk hσ
    rcases S.eq_empty_or_nonempty with h | ⟨p, hp⟩
    · subst h; rw [← hk]; simp
    · have hqS : σ p ∈ S := (hσ.2 p hp).1
      have hqp : σ p ≠ p := (hσ.2 p hp).2.1
      have hc : ((S.erase p).erase (σ p)).card = k - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hqp, hqS⟩), Finset.card_erase_of_mem hp, hk]; omega
      have h2 : 2 ≤ k := by
        have : 1 < S.card := Finset.one_lt_card.2 ⟨p, hp, σ p, hqS, hqp.symm⟩
        omega
      have := ih (k - 2) (by omega) _ _ σ hc (pairsOn_erase hσ hp)
      obtain ⟨j, hj⟩ := this
      exact ⟨j + 1, by omega⟩

end PairDec

namespace DegSeq

open PairDec

variable {n : ℕ} (D : DegSeq n)

/-- A pairing as a map on `ℕ` (the identity beyond the points). -/
def pext (π : D.Pairing) : ℕ → ℕ := fun t => if h : t < D.M then (π ⟨t, h⟩ : ℕ) else t

theorem pext_lt (π : D.Pairing) (p : Fin D.M) : D.pext π p = π p := by simp [pext]

theorem pext_inj : Function.Injective D.pext := by
  intro π π' h
  funext p
  have := congrFun h p
  rw [pext_lt, pext_lt] at this
  exact Fin.ext this

theorem mem_pairings_iff {π : D.Pairing} : π ∈ D.pairings ↔ PairsOn (Finset.range D.M) id (D.pext π) := by
  rw [mem_pairings]
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have : ¬ t < D.M := by simpa using ht
      simp [pext, this]
    · have ht' : t < D.M := by simpa using ht
      have e : D.pext π t = π ⟨t, ht'⟩ := by simp [pext, ht']
      rw [e, Finset.mem_range]
      refine ⟨(π ⟨t, ht'⟩).2, fun h' => (h ⟨t, ht'⟩).2 (Fin.ext h'), ?_⟩
      rw [pext_lt, (h ⟨t, ht'⟩).1]
  · intro h p
    obtain ⟨-, h2, h3⟩ := h.2 p (Finset.mem_range.2 p.2)
    rw [pext_lt] at h2 h3
    rw [pext_lt] at h3
    exact ⟨Fin.ext h3, fun h' => h2 (by rw [h'])⟩

theorem exists_pext {σ : ℕ → ℕ} (h : PairsOn (Finset.range D.M) id σ) : ∃ π : D.Pairing, D.pext π = σ := by
  refine ⟨fun p => ⟨σ p, Finset.mem_range.1 (h.2 p (Finset.mem_range.2 p.2)).1⟩, ?_⟩
  funext t
  by_cases ht : t < D.M
  · simp [pext, ht]
  · simp only [pext, ht, dif_neg, not_false_eq_true]
    exact (h.1 t (by simpa using ht)).symm

theorem pairings_eq_empty (hM : ¬ Even D.M) : D.pairings = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun π hπ => hM ?_
  have := pairsOn_even D.M (Finset.range D.M) id _ (Finset.card_range _) ((D.mem_pairings_iff).1 hπ)
  exact this

open Classical in
/-- The index of a pairing: the number decoding to it. -/
noncomputable def pidx (π : D.Pairing) : ℕ :=
  if h : ∃ r < npair D.M, dec (D.M / 2) id (Finset.range D.M) r = D.pext π then Nat.find h else 0

theorem card_range_even (hM : Even D.M) : (Finset.range D.M).card = 2 * (D.M / 2) := by
  obtain ⟨j, hj⟩ := hM; rw [Finset.card_range, hj]; omega

theorem npair_eq (hM : Even D.M) : npair D.M = npair (2 * (D.M / 2)) := by
  obtain ⟨j, hj⟩ := hM; rw [hj]; congr 1; omega

theorem pidx_spec (hM : Even D.M) {π : D.Pairing} (hπ : π ∈ D.pairings) :
    D.pidx π < npair D.M ∧ dec (D.M / 2) id (Finset.range D.M) (D.pidx π) = D.pext π := by
  classical
  have hspec := dec_spec (D.M / 2) (Finset.range D.M) id (D.card_range_even hM)
  obtain ⟨r, hr, hd⟩ := hspec.2.2 _ ((D.mem_pairings_iff).1 hπ)
  have hex : ∃ r < npair D.M, dec (D.M / 2) id (Finset.range D.M) r = D.pext π := ⟨r, by rwa [npair_eq D hM], hd⟩
  have hp : D.pidx π = Nat.find hex := by unfold pidx; rw [dif_pos hex]
  rw [hp]
  exact Nat.find_spec hex

theorem pidx_injOn (hM : Even D.M) : Set.InjOn D.pidx D.pairings := by
  intro π hπ π' hπ' h
  have e1 := (D.pidx_spec hM hπ).2
  have e2 := (D.pidx_spec hM hπ').2
  rw [h] at e1
  exact D.pext_inj (e1.symm.trans e2)

/-- **The number of pairings** is `npair M`. -/
theorem card_pairings (hM : Even D.M) : D.pairings.card = npair D.M := by
  have hspec := dec_spec (D.M / 2) (Finset.range D.M) id (D.card_range_even hM)
  rw [← Finset.card_range (npair D.M)]
  refine Finset.card_bij (fun π _ => D.pidx π) (fun π hπ => Finset.mem_range.2 (D.pidx_spec hM hπ).1)
    (fun π hπ π' hπ' h => D.pidx_injOn hM hπ hπ' h) (fun r hr => ?_)
  rw [Finset.mem_range] at hr
  rw [npair_eq D hM] at hr
  obtain ⟨π, hπ⟩ := D.exists_pext (hspec.1 r hr)
  have hmem : π ∈ D.pairings := (D.mem_pairings_iff).2 (hπ ▸ hspec.1 r hr)
  refine ⟨π, hmem, ?_⟩
  have h1 := D.pidx_spec hM hmem
  rw [npair_eq D hM] at h1
  exact hspec.2.1 _ h1.1 _ hr (h1.2.trans hπ)

theorem pidx_lt_card (hM : Even D.M) {π : D.Pairing} (hπ : π ∈ D.pairings) : D.pidx π < D.pairings.card := by
  rw [D.card_pairings hM]; exact (D.pidx_spec hM hπ).1

end DegSeq

end RegularSampling
