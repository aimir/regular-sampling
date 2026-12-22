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
`b̲_t(t') / b_t(x')` and fail otherwise. "Fail" (`none`) ends the run. -/
noncomputable def run (S : SwitchSystem X ζ τ) : Rand (Option X) :=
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

/-! ### Skeleton leaf (milestone M2) -/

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
  sorry

end SwitchSystem

end RegularSampling
