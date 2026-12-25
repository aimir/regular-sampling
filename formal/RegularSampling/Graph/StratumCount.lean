/-
  A pairing's multiplicities, loops and doubles as counts over `ℕ` (the form a machine scan computes): points are
  `p < M` with owners `ownN p` and partners `pext π p`, vertex pairs are `q < n²` with `u = q / n`, `w = q mod n`.
-/
import RegularSampling.Graph.Pairing
import RegularSampling.Graph.PairUnif
import RegularSampling.Graph.OwnerList

namespace RegularSampling

/-- A filter over `Fin M` as a count over `ℕ`. -/
theorem card_fin_eq_count {M : ℕ} (P : Fin M → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = Nat.count (fun p => ∃ h : p < M, P ⟨p, h⟩) M := by
  rw [Nat.count_eq_card_filter_range]
  refine Finset.card_bij (fun p _ => p.val) (fun p hp => ?_) (fun p _ q _ h => Fin.ext h) (fun q hq => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨p.2, p.2, hp⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    exact ⟨⟨q, h1⟩, by simpa using h3, rfl⟩

theorem Nat.count_congr_below {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {x : ℕ}
    (h : ∀ t < x, p t ↔ q t) : Nat.count p x = Nat.count q x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (fun t ht => h t (by omega))]
    by_cases hp : p x
    · simp [hp, (h x (by omega)).1 hp]
    · have : ¬ q x := fun hq => hp ((h x (by omega)).2 hq)
      simp [hp, this]

theorem divmod_pair {a b n : ℕ} (hb : b < n) : (a * n + b) / n = a ∧ (a * n + b) % n = b := by
  have hn : 0 < n := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, zero_add, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hb]
  exact ⟨rfl, rfl⟩

/-- Pairs `(u, w) ∈ [0, n)²` as numbers `q < n²`. -/
theorem card_pairs_eq_count {n : ℕ} (P : ℕ → ℕ → Prop) [∀ u w, Decidable (P u w)] :
    (Finset.univ.filter fun uw : Fin n × Fin n => P uw.1 uw.2).card =
      Nat.count (fun q => P (q / n) (q % n)) (n * n) := by
  rw [Nat.count_eq_card_filter_range]
  refine Finset.card_bij (fun uw _ => uw.1.val * n + uw.2.val) (fun uw huw => ?_) (fun a _ b _ h => ?_)
    (fun q hq => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huw
    have h1 := uw.1.2; have h2 := uw.2.2
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by nlinarith, ?_⟩
    rw [(divmod_pair h2).1, (divmod_pair h2).2]
    exact huw
  · have ha1 := a.1.2; have ha2 := a.2.2; have hb1 := b.1.2; have hb2 := b.2.2
    have e1 : (a.1.val * n + a.2.val) / n = (b.1.val * n + b.2.val) / n := by rw [h]
    have e2 : (a.1.val * n + a.2.val) % n = (b.1.val * n + b.2.val) % n := by rw [h]
    rw [(divmod_pair ha2).1, (divmod_pair hb2).1] at e1
    rw [(divmod_pair ha2).2, (divmod_pair hb2).2] at e2
    exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  · simp only [Finset.mem_filter, Finset.mem_range] at hq
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hq
      · exact h
    refine ⟨(⟨q / n, Nat.div_lt_of_lt_mul hq.1⟩, ⟨q % n, Nat.mod_lt _ hn⟩), ?_, ?_⟩
    · simpa using hq.2
    · simp only; exact Nat.div_add_mod' q n

namespace DegSeq

variable {n : ℕ} (D : DegSeq n)

/-- The owners on `ℕ`. -/
def ownN (p : ℕ) : ℕ := (ownL D.inRN D.yN n).getD p 0

theorem ownN_val (p : Fin D.M) : D.ownN p = D.owner p := (D.owner_val p).symm

/-- The multiplicity of `(u, w)` as a count over points. -/
noncomputable def multN (π : D.Pairing) (u w : ℕ) : ℕ :=
  Nat.count (fun p => D.ownN p = u ∧ D.ownN (D.pext π p) = w) D.M

theorem mult_eq_multN (π : D.Pairing) (u w : Fin n) : D.mult π u w = D.multN π u w := by
  classical
  rw [mult, card_fin_eq_count, multN]
  refine Nat.count_congr_below fun p hp => ?_
  simp only [hp, exists_true_left]
  rw [show D.pext π p = (π ⟨p, hp⟩ : ℕ) from D.pext_lt π ⟨p, hp⟩, D.ownN_val ⟨p, hp⟩, D.ownN_val (π ⟨p, hp⟩)]
  simp [Fin.ext_iff]

/-- The number of loop points. -/
noncomputable def loopC (π : D.Pairing) : ℕ := Nat.count (fun p => D.ownN p = D.ownN (D.pext π p)) D.M

theorem loops_eq (π : D.Pairing) : D.loops π = D.loopC π / 2 := by
  classical
  rw [loops, card_fin_eq_count, loopC]
  congr 1
  refine Nat.count_congr_below fun p hp => ?_
  simp only [hp, exists_true_left]
  rw [show D.pext π p = (π ⟨p, hp⟩ : ℕ) from D.pext_lt π ⟨p, hp⟩, D.ownN_val ⟨p, hp⟩, D.ownN_val (π ⟨p, hp⟩)]
  simp [Fin.ext_iff]

/-- The number of doubles, over pairs `q < n²`. -/
noncomputable def dblC (π : D.Pairing) : ℕ :=
  Nat.count (fun q => q / n < q % n ∧ D.multN π (q / n) (q % n) = 2) (n * n)

theorem doubles_eq (π : D.Pairing) : D.doubles π = D.dblC π := by
  classical
  rw [doubles, dblC, ← card_pairs_eq_count (fun u w => u < w ∧ D.multN π u w = 2)]
  congr 1
  ext uw
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mult_eq_multN]
  exact Iff.rfl

/-- The number of pairs of multiplicity above 2. -/
noncomputable def badC (π : D.Pairing) : ℕ := Nat.count (fun q => 2 < D.multN π (q / n) (q % n)) (n * n)

theorem mult_le_two_iff (π : D.Pairing) : (∀ u w, D.mult π u w ≤ 2) ↔ D.badC π = 0 := by
  classical
  have h := card_pairs_eq_count (n := n) (fun u w => 2 < D.multN π u w)
  rw [badC, ← h, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, not_lt, Prod.forall, mult_eq_multN]

/-- **FB's stratum from the counts.** -/
theorem fb_stratum_eq (π : D.Pairing) :
    D.fbSystem.stratum π = if D.loopC π / 2 = 0 ∧ D.badC π = 0 then some (D.dblC π) else none := by
  show (if D.loops π = 0 ∧ ∀ u w, D.mult π u w ≤ 2 then some (D.doubles π) else none) = _
  by_cases h : D.loopC π / 2 = 0 ∧ D.badC π = 0
  · rw [if_pos h, if_pos ⟨by rw [loops_eq]; exact h.1, (mult_le_two_iff D π).2 h.2⟩, doubles_eq]
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    exact h ⟨by rw [← loops_eq]; exact h1, (mult_le_two_iff D π).1 h2⟩

end DegSeq

end RegularSampling
