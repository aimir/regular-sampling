/-
  Uniform pairings by mixed-radix decoding.

  A pairing of a finite set `S ⊆ ℕ` (completing a map `π` off `S`) is decoded from a number `r < (|S| − 1)!!`: pair
  the first point `p` of `S` with the `(r mod (|S| − 1))`-th point of `S \ {p}`, and continue with `r / (|S| − 1)`
  on the rest. `dec_spec`: for `|S|` even this is a bijection from `[0, npair |S|)` onto the completions. It is the
  machine's way to draw a uniform pairing: one uniform index, then a deterministic decoding.
-/
import Mathlib

namespace RegularSampling

namespace PairDec

noncomputable section

/-- `σ` pairs up `S` (a fixed-point-free involution on `S`) and agrees with `π` off `S`. -/
def PairsOn (S : Finset ℕ) (π σ : ℕ → ℕ) : Prop :=
  (∀ t ∉ S, σ t = π t) ∧ ∀ t ∈ S, σ t ∈ S ∧ σ t ≠ t ∧ σ (σ t) = t

/-- The number of pairings of a `k`-set: `(k − 1)!!` for even `k`, `0` for odd `k`. -/
def npair : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | k + 2 => (k + 1) * npair k

/-! ### Selecting the `j`-th element -/

/-- The `j`-th element of `S` (from 0, in increasing order). -/
def sel (S : Finset ℕ) (j : ℕ) : ℕ := Nat.nth (· ∈ S) j

/-- Below `r < count p M` there is a point of `p` with exactly `r` points of `p` before it. -/
theorem exists_of_lt_count (p : ℕ → Prop) [DecidablePred p] {r M : ℕ} (h : r < Nat.count p M) :
    ∃ x < M, p x ∧ Nat.count p x = r := by
  induction M with
  | zero => simp at h
  | succ M ih =>
    by_cases h' : r < Nat.count p M
    · obtain ⟨x, hx, hpx, hc⟩ := ih h'
      exact ⟨x, by omega, hpx, hc⟩
    · rw [Nat.count_succ] at h
      have hp : p M := by by_contra hp; simp [hp] at h; omega
      simp only [hp, if_true] at h
      exact ⟨M, by omega, hp, by omega⟩

/-- The `r`-th point of `p`, for `r < count p M`: below `M`, in `p`, with `r` points before it. -/
theorem nth_spec (p : ℕ → Prop) [DecidablePred p] {r M : ℕ} (h : r < Nat.count p M) :
    Nat.nth p r < M ∧ p (Nat.nth p r) ∧ Nat.count p (Nat.nth p r) = r := by
  obtain ⟨x, hx, hpx, hc⟩ := exists_of_lt_count p h
  have : Nat.nth p r = x := by rw [← hc, Nat.nth_count hpx]
  rw [this]; exact ⟨hx, hpx, hc⟩

/-- A bound above all elements. -/
def bnd (S : Finset ℕ) : ℕ := S.sup id + 1

theorem lt_bnd {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : x < bnd S :=
  Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)

theorem count_mem_of_bound (S : Finset ℕ) {M : ℕ} (hM : ∀ x ∈ S, x < M) : Nat.count (· ∈ S) M = S.card := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨hM x h, h⟩⟩

theorem count_mem_lt {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : Nat.count (· ∈ S) x < S.card := by
  rw [← count_mem_of_bound S (fun y hy => lt_bnd hy)]
  exact Nat.count_strict_mono hx (lt_bnd hx)

theorem sel_spec {S : Finset ℕ} {j : ℕ} (hj : j < S.card) : sel S j ∈ S ∧ Nat.count (· ∈ S) (sel S j) = j := by
  rw [← count_mem_of_bound S (fun y hy => lt_bnd hy)] at hj
  obtain ⟨-, h1, h2⟩ := nth_spec (· ∈ S) hj
  exact ⟨h1, h2⟩

theorem sel_mem {S : Finset ℕ} {j : ℕ} (hj : j < S.card) : sel S j ∈ S := (sel_spec hj).1

theorem sel_inj {S : Finset ℕ} {j₁ j₂ : ℕ} (h₁ : j₁ < S.card) (h₂ : j₂ < S.card) (h : sel S j₁ = sel S j₂) :
    j₁ = j₂ := by
  rw [← (sel_spec h₁).2, ← (sel_spec h₂).2, h]

theorem sel_count {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) : sel S (Nat.count (· ∈ S) x) = x := Nat.nth_count hx

/-! ### Decoding -/

/-- One round: pair the first point `p` with the `(r mod (|S| − 1))`-th point `q` of `S \ {p}`. -/
def step (x : (ℕ → ℕ) × Finset ℕ × ℕ) : (ℕ → ℕ) × Finset ℕ × ℕ :=
  (Function.update (Function.update x.1 (sel x.2.1 0) (sel (x.2.1.erase (sel x.2.1 0)) (x.2.2 % (x.2.1.erase (sel x.2.1 0)).card)))
      (sel (x.2.1.erase (sel x.2.1 0)) (x.2.2 % (x.2.1.erase (sel x.2.1 0)).card)) (sel x.2.1 0),
    (x.2.1.erase (sel x.2.1 0)).erase (sel (x.2.1.erase (sel x.2.1 0)) (x.2.2 % (x.2.1.erase (sel x.2.1 0)).card)),
    x.2.2 / (x.2.1.erase (sel x.2.1 0)).card)

/-- `m` rounds of decoding. -/
def dec (m : ℕ) (π : ℕ → ℕ) (S : Finset ℕ) (r : ℕ) : ℕ → ℕ := (step^[m] (π, S, r)).1

theorem dec_succ (m : ℕ) (π : ℕ → ℕ) (S : Finset ℕ) (r : ℕ) :
    dec (m + 1) π S r = dec m (step (π, S, r)).1 (step (π, S, r)).2.1 (step (π, S, r)).2.2 := by
  simp only [dec, Function.iterate_succ_apply]

theorem npair_even_succ (m : ℕ) : npair (2 * (m + 1)) = (2 * m + 1) * npair (2 * m) := by
  rw [show 2 * (m + 1) = 2 * m + 2 by ring, npair]

/-- **Decoding is a bijection** from `[0, npair |S|)` onto the completions of `π` pairing up `S` (`|S|` even). -/
theorem dec_spec : ∀ (m : ℕ) (S : Finset ℕ) (π : ℕ → ℕ), S.card = 2 * m →
    (∀ r < npair (2 * m), PairsOn S π (dec m π S r)) ∧
    (∀ r₁ < npair (2 * m), ∀ r₂ < npair (2 * m), dec m π S r₁ = dec m π S r₂ → r₁ = r₂) ∧
    (∀ σ, PairsOn S π σ → ∃ r < npair (2 * m), dec m π S r = σ)
  | 0, S, π, hS => by
    have hS0 : S = ∅ := Finset.card_eq_zero.1 hS
    subst hS0
    refine ⟨fun r _ => ⟨fun t _ => rfl, fun t ht => absurd ht (Finset.notMem_empty t)⟩,
      fun r₁ h₁ r₂ h₂ _ => by simp [npair] at h₁ h₂; omega, fun σ hσ => ⟨0, by simp [npair], ?_⟩⟩
    funext t
    exact (hσ.1 t (Finset.notMem_empty t)).symm
  | m + 1, S, π, hS => by
    have hS0 : 0 < S.card := by omega
    set p := sel S 0 with hp
    have hpS : p ∈ S := sel_mem hS0
    set T := S.erase p with hT
    have hTc : T.card = 2 * m + 1 := by rw [hT, Finset.card_erase_of_mem hpS, hS]; omega
    -- the round for a given `r`
    have hround : ∀ r, step (π, S, r) = (Function.update (Function.update π p (sel T (r % (2 * m + 1))))
        (sel T (r % (2 * m + 1))) p, T.erase (sel T (r % (2 * m + 1))), r / (2 * m + 1)) := by
      intro r; simp only [step, ← hp, ← hT, hTc]
    have hq : ∀ r, sel T (r % (2 * m + 1)) ∈ T := fun r => sel_mem (by rw [hTc]; exact Nat.mod_lt _ (by omega))
    have hqp : ∀ r, sel T (r % (2 * m + 1)) ≠ p := fun r h => by
      have := hq r; rw [h, hT] at this; simp at this
    have hqS : ∀ r, sel T (r % (2 * m + 1)) ∈ S := fun r => Finset.mem_of_mem_erase (hq r)
    have hS' : ∀ r, (T.erase (sel T (r % (2 * m + 1)))).card = 2 * m := fun r => by
      rw [Finset.card_erase_of_mem (hq r), hTc]; omega
    have hmemS' : ∀ q t, t ∈ T.erase q ↔ t ∈ S ∧ t ≠ p ∧ t ≠ q := fun q t => by
      simp only [hT, Finset.mem_erase]; tauto
    refine ⟨fun r hr => ?_, fun r₁ h₁ r₂ h₂ he => ?_, fun σ hσ => ?_⟩
    · -- the decoded map pairs up `S`
      rw [dec_succ, hround]
      set q := sel T (r % (2 * m + 1))
      have hr' : r / (2 * m + 1) < npair (2 * m) := by
        rw [npair_even_succ] at hr; exact Nat.div_lt_of_lt_mul hr
      have ih := (dec_spec m _ (Function.update (Function.update π p q) q p) (hS' r)).1 _ hr'
      set σ := dec m (Function.update (Function.update π p q) q p) (T.erase q) (r / (2 * m + 1))
      have hσp : σ p = q := by
        rw [ih.1 p (by rw [hmemS']; tauto), Function.update_of_ne (hqp r).symm, Function.update_self]
      have hσq : σ q = p := by rw [ih.1 q (by rw [hmemS']; tauto), Function.update_self]
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · have htp : t ≠ p := fun h => ht (h ▸ hpS)
        have htq : t ≠ q := fun h => ht (h ▸ hqS r)
        rw [ih.1 t (by rw [hmemS']; tauto), Function.update_of_ne htq, Function.update_of_ne htp]
      · by_cases htp : t = p
        · subst htp; rw [hσp, hσq]; exact ⟨hqS r, hqp r, rfl⟩
        by_cases htq : t = q
        · subst htq; rw [hσq, hσp]; exact ⟨hpS, (hqp r).symm, rfl⟩
        have ht' : t ∈ T.erase q := by rw [hmemS']; exact ⟨ht, htp, htq⟩
        obtain ⟨h1, h2, h3⟩ := ih.2 t ht'
        exact ⟨((hmemS' q _).1 h1).1, h2, h3⟩
    · -- injectivity
      rw [dec_succ, dec_succ, hround, hround] at he
      set q₁ := sel T (r₁ % (2 * m + 1))
      set q₂ := sel T (r₂ % (2 * m + 1))
      have hr₁ : r₁ / (2 * m + 1) < npair (2 * m) := by
        rw [npair_even_succ] at h₁; exact Nat.div_lt_of_lt_mul h₁
      have hr₂ : r₂ / (2 * m + 1) < npair (2 * m) := by
        rw [npair_even_succ] at h₂; exact Nat.div_lt_of_lt_mul h₂
      have ih₁ := (dec_spec m _ (Function.update (Function.update π p q₁) q₁ p) (hS' r₁)).1 _ hr₁
      have ih₂ := (dec_spec m _ (Function.update (Function.update π p q₂) q₂ p) (hS' r₂)).1 _ hr₂
      have e₁ := ih₁.1 p (by rw [hmemS']; tauto)
      have e₂ := ih₂.1 p (by rw [hmemS']; tauto)
      rw [Function.update_of_ne (hqp r₁).symm, Function.update_self] at e₁
      rw [Function.update_of_ne (hqp r₂).symm, Function.update_self] at e₂
      have hqq : q₁ = q₂ := by rw [← e₁, ← e₂, he]
      have hj : r₁ % (2 * m + 1) = r₂ % (2 * m + 1) :=
        sel_inj (by rw [hTc]; exact Nat.mod_lt _ (by omega)) (by rw [hTc]; exact Nat.mod_lt _ (by omega)) hqq
      have hq' : q₂ = q₁ := hqq.symm
      rw [hq'] at he
      have hd := (dec_spec m _ (Function.update (Function.update π p q₁) q₁ p) (hS' r₁)).2.1 _ hr₁ _
        hr₂ he
      have e1 := Nat.div_add_mod r₁ (2 * m + 1)
      have e2 := Nat.div_add_mod r₂ (2 * m + 1)
      rw [hd, hj] at e1
      exact e1.symm.trans e2
    · -- surjectivity
      set q := σ p
      have hqS : q ∈ S := (hσ.2 p hpS).1
      have hqp : q ≠ p := (hσ.2 p hpS).2.1
      have hσq : σ q = p := (hσ.2 p hpS).2.2
      have hqT : q ∈ T := by rw [hT, Finset.mem_erase]; exact ⟨hqp, hqS⟩
      set j := Nat.count (· ∈ T) q
      have hj : j < 2 * m + 1 := by rw [← hTc]; exact count_mem_lt hqT
      have hselj : sel T j = q := sel_count hqT
      have hσ' : PairsOn (T.erase q) (Function.update (Function.update π p q) q p) σ := by
        refine ⟨fun t ht => ?_, fun t ht => ?_⟩
        · by_cases htq : t = q
          · subst htq; rw [Function.update_self]; exact hσq
          by_cases htp : t = p
          · subst htp; rw [Function.update_of_ne htq, Function.update_self]
          rw [Function.update_of_ne htq, Function.update_of_ne htp]
          exact hσ.1 t (fun h => ht (by rw [hmemS']; exact ⟨h, htp, htq⟩))
        · rw [hmemS'] at ht
          obtain ⟨htS, htp, htq⟩ := ht
          obtain ⟨h1, h2, h3⟩ := hσ.2 t htS
          refine ⟨?_, h2, h3⟩
          rw [hmemS']
          refine ⟨h1, fun h => htq ?_, fun h => htp ?_⟩
          · rw [← h3, h]
          · rw [← h3, h, hσq]
      obtain ⟨r', hr', hdec⟩ := (dec_spec m _ _ (by rw [Finset.card_erase_of_mem hqT, hTc]; omega)).2.2 σ hσ'
      refine ⟨j + (2 * m + 1) * r', ?_, ?_⟩
      · rw [npair_even_succ]
        have : (2 * m + 1) * r' + (2 * m + 1) ≤ (2 * m + 1) * npair (2 * m) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr'
        omega
      · rw [dec_succ, hround]
        have e1 : (j + (2 * m + 1) * r') % (2 * m + 1) = j := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
        have e2 : (j + (2 * m + 1) * r') / (2 * m + 1) = r' := by
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
        rw [e1, e2, hselj]
        exact hdec

end

end PairDec

end RegularSampling
