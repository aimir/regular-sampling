/-
  Generic f/b-rejection samplers over a stratified switching system, and their exact per-state output probability
  (full_proof.md I.6, Lemma CPROB). The switching samplers FB and FB′ (`Graph/Switchings.lean`) are instances.
-/
import RegularSampling.Prob.Basic

namespace RegularSampling

open scoped ENNReal

/-- A stratified switching system.
* `states`: the state space (pairings); a run starts from a uniform state.
* `stratum`: the stratum of a state. `strata` is the finite set of strata a run can visit; `rank` decreases along
  every switching between them.
* `initial`: the strata a run may start in (outside them it fails at once); `final`: the strata where it stops and
  outputs the state.
* `slots x`: the switching slots at `x` (valid or not), and `move x z` the result of slot `z` (`none` if invalid).
* `fbar t`: the slot count of stratum `t`; `blo t t'`: a lower bound on the number of (state, slot) pairs from stratum
  `t` that land on any given state of stratum `t'`.
* `stepWork`, `stepSize`: declared work of one switching step (computing the slot, its validity and the count `b`). -/
structure SwitchSystem (X ζ τ : Type) where
  states : Finset X
  stratum : X → τ
  strata : Finset τ
  rank : τ → ℕ
  initial : τ → Bool
  final : τ → Bool
  slots : X → Finset ζ
  move : X → ζ → Option X
  fbar : τ → ℕ
  blo : τ → τ → ℕ
  stepWork : ℕ
  stepSize : ℕ

theorem Rand.mass_bind_of {α β : Type} (p : Rand α) (k : α → Rand β) (hk : ∀ a, p.dist a ≠ 0 → (k a).mass = 1) :
    (Rand.bind p k).mass = p.mass := by
  rw [Rand.mass_bind_eq, Rand.mass]
  refine tsum_congr fun a => ?_
  by_cases h : p.dist a = 0
  · simp [h]
  · rw [hk a h, mul_one]

theorem Rand.bernoulli_mass (q : ℚ) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (Rand.bernoulli q).mass = 1 := by
  rw [Rand.mass, Rand.tsum_bool, Rand.bernoulli_dist q h0 h1, Rand.bernoulli_dist q h0 h1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have : (q : ℝ) ≤ 1 := by exact_mod_cast h1
  rw [← ENNReal.ofReal_add (by linarith) (by exact_mod_cast h0)]
  simp

namespace SwitchSystem

variable {X ζ τ : Type}

open Classical in
/-- `b_t(x')`: the number of (state, slot) pairs from stratum `t` whose switching lands on `x'`. -/
noncomputable def bcount (S : SwitchSystem X ζ τ) (t : τ) (x' : X) : ℕ :=
  ((S.states.sigma fun x => S.slots x).filter
    (fun p => S.stratum p.1 = t ∧ S.move p.1 p.2 = some x')).card

open Classical in
/-- One run of the f/b-rejection sampler: a uniform initial state (fail unless its stratum is initial), then
switchings until a final stratum. After a switching from stratum `t` to `x'`, continue with probability
`b̲_t(t') / b_t(x')` and fail otherwise. "Fail" (`none`) ends the run; with no states at all it fails at once. -/
noncomputable def run (S : SwitchSystem X ζ τ) : Rand (Option X) :=
  if S.states = ∅ then .pure none else
  .bind (Rand.uniform S.states) fun x₀ =>
  if S.initial (S.stratum x₀) then
    .iter x₀ fun x =>
      if S.final (S.stratum x) then .pure (.inr (some x))
      else if (S.slots x).Nonempty then
        .bind (.work S.stepWork S.stepSize) fun _ =>
        .bind (Rand.uniform (S.slots x)) fun z =>
          match S.move x z with
          | none => .pure (.inr none)
          | some x' =>
            .bind (Rand.bernoulli ((S.blo (S.stratum x) (S.stratum x') : ℚ) / S.bcount (S.stratum x) x')) fun c =>
              .pure (if c then .inl x' else .inr none)
      else .pure (.inr none)
  else .pure none

/-- Every stratum of `strata` has rank at most this bound. -/
def rankBound (S : SwitchSystem X ζ τ) : ℕ := S.strata.sup S.rank

open Classical in
/-- The visit probability `σ(t')` of each state of stratum `t'` (Lemma CPROB):
`σ(t') = [t' initial] / |states| + Σ_{t ∈ strata, rank t > rank t', t not final} σ(t) · b̲_t(t') / f̄(t)`. -/
noncomputable def sigma (S : SwitchSystem X ζ τ) (t' : τ) : ℚ :=
  (if S.initial t' then 1 / (S.states.card : ℚ) else 0) +
    ∑ t ∈ (S.strata.filter (fun t => S.rank t' < S.rank t ∧ S.final t = false)).attach,
      sigma S t.1 * S.blo t.1 t' / S.fbar t.1
termination_by S.rankBound - S.rank t'
decreasing_by
  have ht := t.2
  simp only [Finset.mem_filter] at ht
  have hle : S.rank t.1 ≤ S.rankBound := Finset.le_sup ht.1
  omega

/-! ### Proof of Lemma CPROB (milestone M2) -/

variable (S : SwitchSystem X ζ τ)

open Classical in
/-- The body of a run's iteration. -/
noncomputable def body (x : X) : Rand (X ⊕ Option X) :=
  if S.final (S.stratum x) then .pure (.inr (some x))
  else if (S.slots x).Nonempty then
    .bind (.work S.stepWork S.stepSize) fun _ =>
    .bind (Rand.uniform (S.slots x)) fun z =>
      match S.move x z with
      | none => .pure (.inr none)
      | some x' =>
        .bind (Rand.bernoulli ((S.blo (S.stratum x) (S.stratum x') : ℚ) / S.bcount (S.stratum x) x')) fun c =>
          .pure (if c then .inl x' else .inr none)
  else .pure (.inr none)

noncomputable def D (x : X) (y : X ⊕ Option X) : ℝ≥0∞ := (S.body x).dist y

open Classical in
theorem run_eq (hst : S.states.Nonempty) : S.run = .bind (Rand.uniform S.states) fun x₀ =>
    if S.initial (S.stratum x₀) then .iter x₀ S.body else .pure none := by
  unfold run body; rw [if_neg hst.ne_empty]

theorem run_empty (hst : S.states = ∅) : S.run = .pure none := by
  unfold run; rw [if_pos hst]

open Classical in
theorem D_inr_some (x y : X) : S.D x (.inr (some y)) = if S.final (S.stratum x) = true ∧ x = y then 1 else 0 := by
  unfold D body
  by_cases hf : S.final (S.stratum x) = true
  · simp only [hf, ↓reduceIte, true_and]
    by_cases hxy : x = y
    · simp [Rand.dist_pure, hxy]
    · simp [Rand.dist_pure, hxy]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, false_and]
    by_cases hs : (S.slots x).Nonempty
    · simp only [hs, ↓reduceIte]
      rw [Rand.dist_bind_work, Rand.dist_bind]
      refine tsum_eq_zero_iff.2 fun z => ?_
      split
      · simp [Rand.dist_pure]
      · rw [Rand.dist_bind]
        refine mul_eq_zero.2 (Or.inr (tsum_eq_zero_iff.2 fun c => ?_))
        cases c <;> simp [Rand.dist_pure]
    · simp [hs, Rand.dist_pure]

open Classical in
/-- The probability `q = b̲_t(t') / b_t(x')` of continuing after a switching from `x` lands on `x'`. -/
noncomputable def contProb (x x' : X) : ℝ≥0∞ :=
  (Rand.bernoulli ((S.blo (S.stratum x) (S.stratum x') : ℚ) / S.bcount (S.stratum x) x')).dist true

open Classical in
theorem D_inl (x y : X) : S.D x (.inl y) =
    if S.final (S.stratum x) = false ∧ (S.slots x).Nonempty then
      ((S.slots x).card : ℝ≥0∞)⁻¹ * (((S.slots x).filter fun z => S.move x z = some y).card : ℝ≥0∞) *
        S.contProb x y
    else 0 := by
  unfold D body
  by_cases hf : S.final (S.stratum x) = true
  · simp [hf, Rand.dist_pure]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hs : (S.slots x).Nonempty
    · simp only [hs, ↓reduceIte]
      rw [Rand.dist_bind_work, Rand.dist_bind]
      simp_rw [Rand.uniform_dist _ hs]
      rw [tsum_eq_sum (s := S.slots x) (fun z hz => by simp [hz]), Finset.card_filter, Nat.cast_sum,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz => ?_
      simp only [hz, ↓reduceIte]
      split
      · rename_i hm; simp [Rand.dist_pure, hm]
      · rename_i x'' hm
        rw [Rand.dist_bind, tsum_bool]
        by_cases hy : x'' = y
        · subst hy; simp [Rand.dist_pure, hm, contProb]
        · have : S.move x z ≠ some y := by rw [hm]; simpa using hy
          simp [Rand.dist_pure, hy, this]
    · simp [hs, Rand.dist_pure]

theorem contProb_eq (x y : X) (hle : S.blo (S.stratum x) (S.stratum y) ≤ S.bcount (S.stratum x) y) :
    S.contProb x y = ENNReal.ofReal (((S.blo (S.stratum x) (S.stratum y) : ℚ) / S.bcount (S.stratum x) y : ℚ)) := by
  unfold contProb
  rw [Rand.bernoulli_dist _ (by positivity) ?_]
  · simp
  · rcases Nat.eq_zero_or_pos (S.bcount (S.stratum x) y) with h0 | h0
    · simp [h0]
    · rw [div_le_one (by exact_mod_cast h0)]; exact_mod_cast hle

open Classical in
/-- The total continuation mass into `y` from one stratum: `Σ_{w ∈ t} D w (inl y) = b̲_t(t_y) / f̄(t)`. -/
theorem sum_D_stratum
    (h_slots : ∀ x ∈ S.states, S.stratum x ∈ S.strata → S.final (S.stratum x) = false →
      (S.slots x).card = S.fbar (S.stratum x))
    (y : X) (t : τ) (ht : t ∈ S.strata) (hf : S.final t = false)
    (hle : S.blo t (S.stratum y) ≤ S.bcount t y) :
    ∑ w ∈ S.states.filter (fun w => S.stratum w = t), S.D w (.inl y) =
      ENNReal.ofReal (((S.blo t (S.stratum y) : ℚ) / S.fbar t : ℚ)) := by
  have hcount : (S.bcount t y : ℝ≥0∞) =
      ∑ w ∈ S.states.filter (fun w => S.stratum w = t),
        (((S.slots w).filter fun z => S.move w z = some y).card : ℝ≥0∞) := by
    unfold bcount
    rw [Finset.card_filter, Finset.sum_sigma, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w hw => ?_
    by_cases hwt : S.stratum w = t
    · rw [if_pos hwt, Finset.card_filter]; push_cast; simp [hwt]
    · rw [if_neg hwt]; simp [hwt]
  rcases Nat.eq_zero_or_pos (S.fbar t) with h0 | h0
  · -- no slots: nothing moves
    rw [Finset.sum_eq_zero]
    · simp [h0]
    · intro w hw
      obtain ⟨hws, hwt⟩ := Finset.mem_filter.1 hw
      rw [D_inl]
      have : ¬ (S.slots w).Nonempty := by
        rw [← Finset.card_pos, h_slots w hws (hwt ▸ ht) (hwt ▸ hf), hwt, h0]; exact lt_irrefl 0
      simp [this]
  · have hterm : ∀ w ∈ S.states.filter (fun w => S.stratum w = t), S.D w (.inl y) =
        (S.fbar t : ℝ≥0∞)⁻¹ * (((S.slots w).filter fun z => S.move w z = some y).card : ℝ≥0∞) *
          ENNReal.ofReal (((S.blo t (S.stratum y) : ℚ) / S.bcount t y : ℚ)) := by
      intro w hw
      obtain ⟨hws, hwt⟩ := Finset.mem_filter.1 hw
      have hcard := h_slots w hws (hwt ▸ ht) (hwt ▸ hf)
      have hne : (S.slots w).Nonempty := by rw [← Finset.card_pos, hcard, hwt]; exact h0
      rw [D_inl, if_pos ⟨hwt ▸ hf, hne⟩, hcard, hwt, contProb_eq S w y (hwt ▸ hle), hwt]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.mul_sum, ← hcount]
    rcases Nat.eq_zero_or_pos (S.bcount t y) with hb | hb
    · have : S.blo t (S.stratum y) = 0 := Nat.le_zero.1 (hb ▸ hle)
      simp [this]
    · rw [mul_comm ((S.fbar t : ℝ≥0∞)⁻¹), mul_comm, ← mul_assoc]
      rw [show (((S.blo t (S.stratum y) : ℚ) / S.bcount t y : ℚ) : ℝ) = (S.blo t (S.stratum y) : ℝ) / S.bcount t y by
        push_cast; rfl]
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        ENNReal.div_mul_cancel (by exact_mod_cast hb.ne') (ENNReal.natCast_ne_top _)]
      rw [show (((S.blo t (S.stratum y) : ℚ) / S.fbar t : ℚ) : ℝ) = (S.blo t (S.stratum y) : ℝ) / S.fbar t by
        push_cast; rfl]
      rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast h0), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
        div_eq_mul_inv]

theorem sigma_nonneg : ∀ t, 0 ≤ S.sigma t := by
  suffices h : ∀ n t, S.rankBound - S.rank t < n → 0 ≤ S.sigma t from fun t => h _ t (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro t h; omega
  | succ n ih =>
    intro t hn
    rw [sigma]
    refine add_nonneg (by split_ifs <;> positivity) (Finset.sum_nonneg fun t' _ => ?_)
    have ht' := t'.2
    simp only [Finset.mem_filter] at ht'
    have hle : S.rank t'.1 ≤ S.rankBound := Finset.le_sup ht'.1
    exact div_nonneg (mul_nonneg (ih t'.1 (by omega)) (by positivity)) (by positivity)

open Classical in
/-- The initial mass: a uniform state, kept if its stratum is initial. -/
noncomputable def mu0 (x : X) : ℝ≥0∞ :=
  if x ∈ S.states ∧ S.initial (S.stratum x) = true then (S.states.card : ℝ≥0∞)⁻¹ else 0

/-- Forward masses live on visited strata. -/
theorem fwd_support (h_init : ∀ t, S.initial t = true → t ∈ S.strata)
    (h_move : ∀ x ∈ S.states, S.stratum x ∈ S.strata → S.final (S.stratum x) = false →
      ∀ z ∈ S.slots x, ∀ x', S.move x z = some x' →
        x' ∈ S.states ∧ S.stratum x' ∈ S.strata ∧ S.rank (S.stratum x') < S.rank (S.stratum x)) :
    ∀ k x, Rand.fwd S.D S.mu0 k x ≠ 0 → x ∈ S.states ∧ S.stratum x ∈ S.strata := by
  classical
  intro k
  induction k with
  | zero =>
    intro x hx
    simp only [Rand.fwd, mu0] at hx
    split_ifs at hx with h
    · exact ⟨h.1, h_init _ h.2⟩
    · exact absurd rfl hx
  | succ k ih =>
    intro x hx
    simp only [Rand.fwd] at hx
    obtain ⟨w, hw⟩ : ∃ w, Rand.fwd S.D S.mu0 k w * S.D w (.inl x) ≠ 0 := by
      by_contra hcon; push Not at hcon; exact hx (tsum_eq_zero_iff.2 hcon)
    have hw1 : Rand.fwd S.D S.mu0 k w ≠ 0 := left_ne_zero_of_mul hw
    have hw2 : S.D w (.inl x) ≠ 0 := right_ne_zero_of_mul hw
    obtain ⟨hws, hwl⟩ := ih w hw1
    rw [D_inl] at hw2
    split_ifs at hw2 with hc
    · obtain ⟨z, hz⟩ : ((S.slots w).filter fun z => S.move w z = some x).Nonempty := by
        rw [← Finset.card_pos]; by_contra h0; simp at h0
        simp at hw2; obtain ⟨⟨z, hz, hzm⟩, -⟩ := hw2; exact h0 hz hzm
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
      obtain ⟨h1, h2, -⟩ := h_move w hws hwl hc.1 z hz1 x hz2
      exact ⟨h1, h2⟩
    · exact absurd rfl hw2

open Classical in
/-- **CPROB core**: the total forward mass of a visited state is `σ` of its stratum. -/
theorem fwd_total (h_init : ∀ t, S.initial t = true → t ∈ S.strata)
    (h_slots : ∀ x ∈ S.states, S.stratum x ∈ S.strata → S.final (S.stratum x) = false →
      (S.slots x).card = S.fbar (S.stratum x))
    (h_move : ∀ x ∈ S.states, S.stratum x ∈ S.strata → S.final (S.stratum x) = false →
      ∀ z ∈ S.slots x, ∀ x', S.move x z = some x' →
        x' ∈ S.states ∧ S.stratum x' ∈ S.strata ∧ S.rank (S.stratum x') < S.rank (S.stratum x))
    (h_blo : ∀ x' ∈ S.states, S.stratum x' ∈ S.strata → ∀ t ∈ S.strata, S.final t = false →
      S.blo t (S.stratum x') ≤ S.bcount t x') :
    ∀ y ∈ S.states, S.stratum y ∈ S.strata →
      ∑' k, Rand.fwd S.D S.mu0 k y = ENNReal.ofReal (S.sigma (S.stratum y)) := by
  suffices h : ∀ n y, y ∈ S.states → S.stratum y ∈ S.strata → S.rankBound - S.rank (S.stratum y) < n →
      ∑' k, Rand.fwd S.D S.mu0 k y = ENNReal.ofReal (S.sigma (S.stratum y)) from
    fun y hy hl => h _ y hy hl (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro y _ _ h; omega
  | succ n ih =>
    intro y hy hl hn
    set T' := S.strata.filter (fun t => S.rank (S.stratum y) < S.rank t ∧ S.final t = false) with hT'
    set L := S.states.filter (fun w => S.stratum w ∈ T') with hL
    -- one step back
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [Rand.fwd]
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_right]
    have hw : ∀ w, (∑' k, Rand.fwd S.D S.mu0 k w) * S.D w (.inl y) =
        if w ∈ L then ENNReal.ofReal (S.sigma (S.stratum w)) * S.D w (.inl y) else 0 := by
      intro w
      by_cases hwl : w ∈ S.states ∧ S.stratum w ∈ S.strata
      · by_cases hwT : w ∈ L
        · rw [if_pos hwT]
          obtain ⟨hws, hwT'⟩ := Finset.mem_filter.1 hwT
          obtain ⟨hwst, hrk, -⟩ := Finset.mem_filter.1 hwT'
          have hle : S.rank (S.stratum w) ≤ S.rankBound := Finset.le_sup hwst
          rw [ih w hws hwst (by omega)]
        · rw [if_neg hwT]
          -- D w (inl y) = 0 unless w ∈ L
          have hD : S.D w (.inl y) = 0 := by
            rw [D_inl]
            split_ifs with hc
            · obtain ⟨hcf, -⟩ := hc
              have hzero : ((S.slots w).filter fun z => S.move w z = some y).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro z hz hzm
                obtain ⟨-, -, hrk⟩ := h_move w hwl.1 hwl.2 hcf z hz y hzm
                exact hwT (Finset.mem_filter.2 ⟨hwl.1, Finset.mem_filter.2 ⟨hwl.2, hrk, hcf⟩⟩)
              simp [hzero]
            · rfl
          rw [hD, mul_zero]
      · have hz : ∑' k, Rand.fwd S.D S.mu0 k w = 0 :=
          tsum_eq_zero_iff.2 fun k => by_contra fun hk => hwl (fwd_support S h_init h_move k w hk)
        have hwL : w ∉ L := fun hwL => hwl ⟨(Finset.mem_filter.1 hwL).1,
          (Finset.mem_filter.1 (Finset.mem_filter.1 hwL).2).1⟩
        rw [hz, zero_mul, if_neg hwL]
    simp_rw [hw]
    rw [tsum_eq_sum (s := L) (fun w hw => by simp [hw]), Finset.sum_ite_mem, Finset.inter_self]
    rw [← Finset.sum_fiberwise_of_maps_to (s := L) (t := T') (g := S.stratum)
      (fun w hw => (Finset.mem_filter.1 hw).2)]
    have hfib : ∀ t ∈ T', ∑ w ∈ L.filter (fun w => S.stratum w = t),
        ENNReal.ofReal (S.sigma (S.stratum w)) * S.D w (.inl y) =
        ENNReal.ofReal (S.sigma t) * ENNReal.ofReal (((S.blo t (S.stratum y) : ℚ) / S.fbar t : ℚ)) := by
      intro t ht
      obtain ⟨hts, -, htf⟩ := Finset.mem_filter.1 ht
      have hLt : L.filter (fun w => S.stratum w = t) = S.states.filter (fun w => S.stratum w = t) := by
        ext w; simp only [hL, Finset.mem_filter]
        constructor
        · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ ht⟩, h2⟩
      rw [hLt, Finset.sum_congr rfl (fun w hw => by rw [(Finset.mem_filter.1 hw).2]), ← Finset.mul_sum,
        sum_D_stratum S h_slots y t hts htf (h_blo y hy hl t hts htf)]
    rw [Finset.sum_congr rfl hfib]
    -- compare with the recursion for σ
    have hσ := S.sigma_nonneg
    conv_rhs => rw [sigma]
    rw [Finset.sum_attach T' (fun t => S.sigma t * S.blo t (S.stratum y) / S.fbar t)]
    push_cast
    rw [ENNReal.ofReal_add (by split_ifs <;> positivity)
      (Finset.sum_nonneg fun t _ => div_nonneg (mul_nonneg (by exact_mod_cast hσ t) (by positivity)) (by positivity)),
      ENNReal.ofReal_sum_of_nonneg (fun t _ => div_nonneg (mul_nonneg (by exact_mod_cast hσ t) (by positivity))
        (by positivity))]
    congr 1
    · simp only [mu0, hy, true_and]
      split_ifs
      · have hc : (0 : ℝ) < S.states.card := by exact_mod_cast Finset.card_pos.2 ⟨y, hy⟩
        push_cast
        rw [one_div, ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]
      · simp
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [← ENNReal.ofReal_mul (by exact_mod_cast hσ t), mul_div_assoc]

open Classical in
/-- **Lemma CPROB (generic).** Suppose initial strata are in `strata`; every state of a visited non-final stratum has
`f̄` slots; valid switchings from visited strata land in visited strata of smaller rank; and `b̲` is a valid lower
bound on the counts `b`. Then one run outputs each state of a final visited stratum with probability exactly
`σ(stratum)`, and outputs nothing else. -/
theorem run_dist (S : SwitchSystem X ζ τ)
    (h_init : ∀ t, S.initial t = true → t ∈ S.strata)
    (h_slots : ∀ x ∈ S.states, S.stratum x ∈ S.strata → S.final (S.stratum x) = false →
      (S.slots x).card = S.fbar (S.stratum x))
    (h_move : ∀ x ∈ S.states, S.stratum x ∈ S.strata → S.final (S.stratum x) = false →
      ∀ z ∈ S.slots x, ∀ x', S.move x z = some x' →
        x' ∈ S.states ∧ S.stratum x' ∈ S.strata ∧ S.rank (S.stratum x') < S.rank (S.stratum x))
    (h_blo : ∀ x' ∈ S.states, S.stratum x' ∈ S.strata → ∀ t ∈ S.strata, S.final t = false →
      S.blo t (S.stratum x') ≤ S.bcount t x')
    (x' : X) :
    S.run.dist (some x') =
      if x' ∈ S.states ∧ S.stratum x' ∈ S.strata ∧ S.final (S.stratum x') = true then
        ENNReal.ofReal (S.sigma (S.stratum x'))
      else 0 := by
  by_cases hst : S.states.Nonempty
  swap
  · have he : S.states = ∅ := Finset.not_nonempty_iff_eq_empty.1 hst
    rw [run_empty S he, Rand.dist_pure]
    simp [he]
  have hrun : S.run.dist (some x') = ∑' x, S.mu0 x * Rand.iterLim S.D x (some x') := by
    rw [run_eq S hst, Rand.dist_bind]
    refine tsum_congr fun x => ?_
    rw [Rand.uniform_dist _ hst]
    unfold mu0
    by_cases hx : x ∈ S.states <;> by_cases hi : S.initial (S.stratum x) = true
    · simp only [hx, hi, ↓reduceIte, and_self]; rw [Rand.dist_iter]; rfl
    · simp [hx, hi, Rand.dist_pure]
    · simp [hx, hi]
    · simp [hx, hi]
  rw [hrun, Rand.tsum_mul_iterLim]
  simp_rw [D_inr_some]
  have hk : ∀ k, ∑' x, Rand.fwd S.D S.mu0 k x * (if S.final (S.stratum x) = true ∧ x = x' then 1 else 0) =
      Rand.fwd S.D S.mu0 k x' * (if S.final (S.stratum x') = true then 1 else 0) := by
    intro k
    rw [tsum_eq_single x' (fun x hx => by simp [hx])]
    simp
  simp_rw [hk, ENNReal.tsum_mul_right]
  by_cases hl : x' ∈ S.states ∧ S.stratum x' ∈ S.strata
  · rw [fwd_total S h_init h_slots h_move h_blo x' hl.1 hl.2]
    by_cases hf : S.final (S.stratum x') = true <;> simp [hl, hf]
  · have hz : ∑' k, Rand.fwd S.D S.mu0 k x' = 0 :=
      tsum_eq_zero_iff.2 fun k => by_contra fun hk => hl (fwd_support S h_init h_move k x' hk)
    rw [hz, zero_mul]
    split_ifs with h
    · exact absurd ⟨h.1, h.2.1⟩ hl
    · rfl

/-- **A run terminates almost surely**: it is a ranked iteration on the valid states (the stratum's rank drops at
every switching), and each step is a probability distribution (the acceptance probability `b̲/b` is at most 1). -/
theorem run_mass (S : SwitchSystem X ζ τ)
    (h_init : ∀ t, S.initial t = true → t ∈ S.strata)
    (h_move : ∀ x ∈ S.states, S.stratum x ∈ S.strata → S.final (S.stratum x) = false →
      ∀ z ∈ S.slots x, ∀ x', S.move x z = some x' →
        x' ∈ S.states ∧ S.stratum x' ∈ S.strata ∧ S.rank (S.stratum x') < S.rank (S.stratum x))
    (h_blo : ∀ x' ∈ S.states, S.stratum x' ∈ S.strata → ∀ t ∈ S.strata, S.final t = false →
      S.blo t (S.stratum x') ≤ S.bcount t x') :
    S.run.mass = 1 := by
  classical
  by_cases hst : S.states.Nonempty
  swap
  · rw [run_empty S (Finset.not_nonempty_iff_eq_empty.1 hst)]; exact Rand.mass_pure _
  -- each step of a run from a valid state is a probability distribution
  have hbody : ∀ x, x ∈ S.states → S.stratum x ∈ S.strata → (S.body x).mass = 1 := by
    intro x hx hxs
    unfold body
    split_ifs with hf hs
    · exact Rand.mass_pure _
    · have hf' : S.final (S.stratum x) = false := by simpa using hf
      rw [Rand.mass_bind _ _ (fun _ => ?_), Rand.mass_work]
      rw [Rand.mass_bind_of _ _ (fun z hz => ?_)]
      · exact Rand.uniform_mass _ hs
      · have hz' : z ∈ S.slots x := by
          by_contra hn; exact hz (by rw [Rand.uniform_dist _ hs]; simp [hn])
        split
        · exact Rand.mass_pure _
        · rename_i x' hmv
          obtain ⟨hx's, hx'st, -⟩ := h_move x hx hxs hf' z hz' x' hmv
          have hle := h_blo x' hx's hx'st _ hxs hf'
          rw [Rand.mass_bind _ _ (fun c => Rand.mass_pure _)]
          have hq0 : (0 : ℚ) ≤ (S.blo (S.stratum x) (S.stratum x') : ℚ) / S.bcount (S.stratum x) x' := by positivity
          have hq1 : (S.blo (S.stratum x) (S.stratum x') : ℚ) / S.bcount (S.stratum x) x' ≤ 1 := by
            rcases Nat.eq_zero_or_pos (S.bcount (S.stratum x) x') with h0 | hpos
            · simp [h0]
            · rw [div_le_one (by exact_mod_cast hpos)]; exact_mod_cast hle
          exact Rand.bernoulli_mass _ hq0 hq1
    · exact Rand.mass_pure _
  rw [run_eq S hst, Rand.mass_bind_of _ _ (fun x₀ hx₀ => ?_)]
  · exact Rand.uniform_mass _ hst
  · have hx : x₀ ∈ S.states := by
      by_contra hn; exact hx₀ (by rw [Rand.uniform_dist _ hst]; simp [hn])
    split_ifs with hi
    · rw [Rand.mass]
      have := Rand.iterLim_mass_of_ranked_on S.D (fun x => x ∈ S.states ∧ S.stratum x ∈ S.strata)
        (fun x => S.rank (S.stratum x)) ?_ ?_ x₀ ⟨hx, h_init _ hi⟩
      · exact this
      · intro x x' hgood hD
        by_contra hbad
        refine hD ?_
        unfold D body
        split_ifs with hf hs
        · simp [Rand.dist_pure]
        · have hf' : S.final (S.stratum x) = false := by simpa using hf
          rw [Rand.dist_bind_work, Rand.dist_bind]
          refine ENNReal.tsum_eq_zero.2 fun z => ?_
          by_cases hz : z ∈ S.slots x
          · split
            · simp [Rand.dist_pure]
            · rename_i y hmv
              obtain ⟨hy, hyst, hrk⟩ := h_move x hgood.1 hgood.2 hf' z hz y hmv
              rw [Rand.dist_bind, Rand.tsum_bool]
              by_cases hyx : y = x'
              · subst hyx; exact absurd ⟨⟨hy, hyst⟩, hrk⟩ hbad
              · simp [Rand.dist_pure, Ne.symm hyx, hyx]
          · simp [Rand.uniform_dist _ hs, hz]
        · simp [Rand.dist_pure]
      · intro x hx'
        have := hbody x hx'.1 hx'.2
        rwa [Rand.mass] at this
    · exact Rand.mass_pure _

end SwitchSystem

end RegularSampling
