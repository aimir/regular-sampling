/-
  A calculus for `Rand.dist` and `Rand.cost`: unfolding lemmas, the fixpoint equation of iteration, upper bounds by
  superharmonic functions (Park induction), lower bounds by harmonic functions and almost-sure termination, cost
  bounds by potential functions, and closed forms for `loop`.
-/
import RegularSampling.Prob.Rand

namespace RegularSampling

open scoped ENNReal

/-! ### Sums and suprema in `ℝ≥0∞` -/

/-- Monotone convergence for sums: a sum of monotone suprema is the supremum of the sums. -/
theorem tsum_iSup_of_monotone {ι : Type*} (f : ℕ → ι → ℝ≥0∞) (hf : ∀ i, Monotone (fun N => f N i)) :
    ∑' i, ⨆ N, f N i = ⨆ N, ∑' i, f N i := by
  simp_rw [tsum_eq_iSup_sum]
  rw [iSup_comm]
  congr 1; ext s
  exact ENNReal.finsetSum_iSup_of_monotone (fun i => hf i)

/-- A sum over `σ ⊕ α` splits. -/
theorem tsum_sum_type {σ α : Type*} (g : σ ⊕ α → ℝ≥0∞) :
    ∑' x, g x = ∑' s, g (.inl s) + ∑' a, g (.inr a) :=
  Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable

theorem tsum_option {β : Type} (f : Option β → ℝ≥0∞) : ∑' o, f o = f none + ∑' b, f (some b) := by
  classical
  rw [tsum_eq_add_tsum_ite none]
  congr 1
  have h := (Option.some_injective β).tsum_eq (f := fun o => if o = none then 0 else f o) (by
    intro o ho
    cases o with
    | none => simp at ho
    | some b => exact ⟨b, rfl⟩)
  simp only [reduceCtorEq, ↓reduceIte] at h
  rw [h]
  exact tsum_congr fun o => by congr

namespace Rand

/-! ### Unfolding -/

open Classical in
theorem dist_pure {α : Type} (a b : α) : (pure a : Rand α).dist b = if a = b then 1 else 0 := by
  rw [dist]

theorem dist_coin (b : Bool) : (coin : Rand Bool).dist b = 2⁻¹ := by rw [dist]

theorem dist_work (c s : ℕ) (u : Unit) : (work c s).dist u = 1 := by rw [dist]

theorem dist_bind {α β : Type} (p : Rand α) (k : α → Rand β) (b : β) :
    (bind p k).dist b = ∑' a, p.dist a * (k a).dist b := by rw [dist]

theorem dist_iter {σ α : Type} (s : σ) (f : σ → Rand (σ ⊕ α)) (b : α) :
    (iter s f).dist b = ⨆ N, iterDistAux (fun s x => (f s).dist x) N s b := by rw [dist]

theorem cost_pure {α : Type} (e : ℕ) (a : α) : (pure a : Rand α).cost e = 0 := by rw [cost]

theorem cost_coin (e : ℕ) : (coin : Rand Bool).cost e = 1 := by rw [cost]

theorem cost_work (e c s : ℕ) : (work c s).cost e = (c * (s + 1) ^ e : ℕ) := by rw [cost]

theorem cost_bind {α β : Type} (e : ℕ) (p : Rand α) (k : α → Rand β) :
    (bind p k).cost e = p.cost e + ∑' a, p.dist a * (k a).cost e := by rw [cost]

theorem cost_iter {σ α : Type} (e : ℕ) (s : σ) (f : σ → Rand (σ ⊕ α)) :
    (iter s f).cost e = ⨆ N, iterCostAux (fun s x => (f s).dist x) (fun s => (f s).cost e) N s := by rw [cost]

open Classical in
theorem dist_pure_self {α : Type} (a : α) : (pure a : Rand α).dist a = 1 := by simp [dist_pure]

open Classical in
theorem dist_pure_ne {α : Type} {a b : α} (h : a ≠ b) : (pure a : Rand α).dist b = 0 := by simp [dist_pure, h]

/-- Sums against a point mass. -/
theorem tsum_dist_pure_mul {α : Type} (a : α) (g : α → ℝ≥0∞) :
    ∑' x, (pure a : Rand α).dist x * g x = g a := by
  classical
  rw [tsum_eq_single a (fun x hx => by rw [dist_pure_ne (Ne.symm hx), zero_mul]), dist_pure_self, one_mul]

theorem dist_map {α β : Type} (f : α → β) (p : Rand α) (b : β) :
    (map f p).dist b = ∑' a, p.dist a * (pure (f a) : Rand β).dist b := by
  rw [map, dist_bind]

theorem dist_map_eq {α β : Type} (f : α → β) (p : Rand α) (b : β) [DecidableEq β] :
    (map f p).dist b = ∑' a, if f a = b then p.dist a else 0 := by
  classical
  rw [dist_map]; congr 1; ext a
  rw [dist_pure]; split_ifs <;> simp_all

theorem cost_map {α β : Type} (e : ℕ) (f : α → β) (p : Rand α) : (map f p).cost e = p.cost e := by
  rw [map, cost_bind]; simp [cost_pure]

/-! ### Iteration: one-step operators -/

section Iter

variable {σ α : Type} (D : σ → σ ⊕ α → ℝ≥0∞)

open Classical in
/-- The one-step operator of an iteration with one-step law `D`, acting on result laws `V s b`. -/
noncomputable def stepOp (V : σ → α → ℝ≥0∞) (s : σ) (b : α) : ℝ≥0∞ :=
  ∑' x, D s x * Sum.elim (fun s' => V s' b) (fun a => if a = b then 1 else 0) x

theorem iterDistAux_succ (N : ℕ) (s : σ) (b : α) :
    iterDistAux D (N + 1) s b = stepOp D (iterDistAux D N) s b := rfl

theorem stepOp_mono {V W : σ → α → ℝ≥0∞} (h : ∀ s b, V s b ≤ W s b) (s : σ) (b : α) :
    stepOp D V s b ≤ stepOp D W s b := by
  unfold stepOp
  refine tsum_le_tsum fun x => mul_le_mul_right ?_ _
  cases x with
  | inl s' => exact h s' b
  | inr a => exact le_rfl

theorem iterDistAux_mono_succ : ∀ (N : ℕ) (s : σ) (b : α), iterDistAux D N s b ≤ iterDistAux D (N + 1) s b
  | 0, s, b => by rw [iterDistAux]; exact zero_le
  | N + 1, s, b => by
    rw [iterDistAux_succ, iterDistAux_succ]
    exact stepOp_mono D (fun s b => iterDistAux_mono_succ N s b) s b

theorem iterDistAux_monotone (s : σ) (b : α) : Monotone (fun N => iterDistAux D N s b) :=
  monotone_nat_of_le_succ fun N => iterDistAux_mono_succ D N s b

/-- The limit law of an iteration. -/
noncomputable def iterLim (s : σ) (b : α) : ℝ≥0∞ := ⨆ N, iterDistAux D N s b

open Classical in
/-- **Fixpoint equation**: the limit law satisfies `V = stepOp V`. -/
theorem iterLim_fix (s : σ) (b : α) : iterLim D s b = stepOp D (iterLim D) s b := by
  apply le_antisymm
  · refine iSup_le fun N => ?_
    cases N with
    | zero => rw [iterDistAux]; exact zero_le
    | succ N =>
      rw [iterDistAux_succ]
      exact stepOp_mono D (fun s b => le_iSup (fun N => iterDistAux D N s b) N) s b
  · unfold stepOp iterLim
    have : ∀ x : σ ⊕ α,
        D s x * Sum.elim (fun s' => ⨆ N, iterDistAux D N s' b) (fun a => if a = b then 1 else 0) x =
        ⨆ N, D s x * Sum.elim (fun s' => iterDistAux D N s' b) (fun a => if a = b then 1 else 0) x := by
      intro x
      cases x with
      | inl s' => exact ENNReal.mul_iSup _ _
      | inr a => simp
    simp_rw [this]
    rw [tsum_iSup_of_monotone]
    · refine iSup_le fun N => ?_
      exact le_iSup_of_le (f := fun N => iterDistAux D N s b) (N + 1) le_rfl
    · intro x N M hNM
      cases x with
      | inl s' => exact mul_le_mul_right (iterDistAux_monotone D s' b hNM) _
      | inr a => exact le_rfl

/-- **Upper bound by a superharmonic function** (Park induction). -/
theorem iterLim_le_of_super (V : σ → α → ℝ≥0∞) (hV : ∀ s b, stepOp D V s b ≤ V s b) (s : σ) (b : α) :
    iterLim D s b ≤ V s b := by
  have : ∀ N s b, iterDistAux D N s b ≤ V s b := by
    intro N
    induction N with
    | zero => intro s b; rw [iterDistAux]; exact zero_le
    | succ N ih => intro s b; rw [iterDistAux_succ]; exact (stepOp_mono D ih s b).trans (hV s b)
  exact iSup_le fun N => this N s b

/-- Probability of still running after `N` iterations. -/
noncomputable def runAux : ℕ → σ → ℝ≥0∞
  | 0, _ => 1
  | N + 1, s => ∑' x, D s x * Sum.elim (fun s' => runAux N s') (fun _ => 0) x

/-- With a bounded subharmonic `V ≤ M`: `V ≤ (law within N iterations) + M · P(running after N)`. -/
theorem le_iterDistAux_add_runAux (V : σ → α → ℝ≥0∞) (M : ℝ≥0∞) (hM : ∀ s b, V s b ≤ M)
    (hV : ∀ s b, V s b ≤ stepOp D V s b) :
    ∀ N s b, V s b ≤ iterDistAux D N s b + M * runAux D N s := by
  intro N
  induction N with
  | zero => intro s b; simp [iterDistAux, runAux, hM s b]
  | succ N ih =>
    intro s b
    refine (hV s b).trans ?_
    rw [iterDistAux_succ, stepOp, runAux, ← ENNReal.tsum_mul_left, stepOp, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    cases x with
    | inl s' => rw [mul_left_comm, ← mul_add]; exact mul_le_mul_right (ih s' b) _
    | inr a => simp

/-- **Lower bound by a bounded subharmonic function**, given almost-sure termination from `s`. -/
theorem le_iterLim_of_sub (V : σ → α → ℝ≥0∞) (M : ℝ≥0∞) (hMtop : M ≠ ⊤) (hM : ∀ s b, V s b ≤ M)
    (hV : ∀ s b, V s b ≤ stepOp D V s b) (s : σ) (hterm : ⨅ N, runAux D N s = 0) (b : α) :
    V s b ≤ iterLim D s b := by
  have h : ∀ N, V s b ≤ iterLim D s b + M * runAux D N s := fun N =>
    (le_iterDistAux_add_runAux D V M hM hV N s b).trans
      (add_le_add (le_iSup (fun N => iterDistAux D N s b) N) le_rfl)
  have : V s b ≤ ⨅ N, (iterLim D s b + M * runAux D N s) := le_iInf h
  rwa [← ENNReal.add_iInf, ← ENNReal.mul_iInf (fun h => absurd h hMtop), hterm, mul_zero, add_zero] at this

/-! #### Ranked iterations -/

theorem stepOp_congr {V W : σ → α → ℝ≥0∞} (s : σ) (b : α)
    (h : ∀ s', D s (.inl s') ≠ 0 → V s' b = W s' b) : stepOp D V s b = stepOp D W s b := by
  unfold stepOp
  refine tsum_congr fun x => ?_
  cases x with
  | inl s' =>
    by_cases hD : D s (.inl s') = 0
    · simp [hD]
    · simp [h s' hD]
  | inr a => rfl

/-- **Ranked iterations**: if every step to a new state decreases a rank, the limit law is the unique solution of
the fixpoint equation. -/
theorem iterLim_eq_of_ranked (rank : σ → ℕ) (hrank : ∀ s s', D s (.inl s') ≠ 0 → rank s' < rank s)
    (V : σ → α → ℝ≥0∞) (hV : ∀ s b, V s b = stepOp D V s b) (s : σ) (b : α) : iterLim D s b = V s b := by
  suffices h : ∀ n s, rank s < n → iterLim D s b = V s b from h _ s (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro s hs; omega
  | succ n ih =>
    intro s hs
    rw [iterLim_fix, hV]
    exact stepOp_congr D s b fun s' hD => ih s' (by have := hrank s s' hD; omega)

/-- **Ranked iterations on a closed set of states**, for one result `b`: if positive-probability steps from `good`
states stay `good` and decrease a rank, the limit law at `b` is the unique solution of the fixpoint equation on
`good` states. -/
theorem iterLim_eq_of_ranked_on (good : σ → Prop) (rank : σ → ℕ) (b : α)
    (hgood : ∀ s s', good s → D s (.inl s') ≠ 0 → good s' ∧ rank s' < rank s)
    (V : σ → α → ℝ≥0∞) (hV : ∀ s, good s → V s b = stepOp D V s b) :
    ∀ s, good s → iterLim D s b = V s b := by
  suffices h : ∀ n s, good s → rank s < n → iterLim D s b = V s b from fun s hs => h _ s hs (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro s _ hs; omega
  | succ n ih =>
    intro s hs hr
    rw [iterLim_fix, hV s hs]
    exact stepOp_congr D s b fun s' hD =>
      ih s' (hgood s s' hs hD).1 (by have := (hgood s s' hs hD).2; omega)

/-- **Ranked iterations terminate**: with proper one-step laws on `good` states, the total limit mass is 1. -/
theorem iterLim_mass_of_ranked_on (good : σ → Prop) (rank : σ → ℕ)
    (hgood : ∀ s s', good s → D s (.inl s') ≠ 0 → good s' ∧ rank s' < rank s)
    (hD : ∀ s, good s → ∑' x, D s x = 1) : ∀ s, good s → ∑' b, iterLim D s b = 1 := by
  classical
  suffices h : ∀ n s, good s → rank s < n → ∑' b, iterLim D s b = 1 from fun s hs => h _ s hs (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro s _ hs; omega
  | succ n ih =>
    intro s hs hr
    have : ∀ b, iterLim D s b = stepOp D (iterLim D) s b := fun b => iterLim_fix D s b
    simp_rw [this, stepOp]
    rw [tsum_comm]
    conv_rhs => rw [← hD s hs]
    refine tsum_congr fun x => ?_
    rw [ENNReal.tsum_mul_left]
    cases x with
    | inl s' =>
      by_cases h0 : D s (.inl s') = 0
      · simp [h0]
      · simp only [Sum.elim_inl]
        rw [ih s' (hgood s s' hs h0).1 (by have := (hgood s s' hs h0).2; omega), mul_one]
    | inr a =>
      simp only [Sum.elim_inr]
      rw [tsum_eq_single a (fun b hb => by simp [Ne.symm hb])]; simp

/-! #### Payoffs on an invariant set of states -/

/-- The one-step operator for the expected payoff `h` of the result. -/
noncomputable def stepPay (h : α → ℝ≥0∞) (V : σ → ℝ≥0∞) (s : σ) : ℝ≥0∞ := ∑' x, D s x * Sum.elim V h x

theorem iterDistAux_payoff_succ (h : α → ℝ≥0∞) (N : ℕ) (s : σ) :
    ∑' b, iterDistAux D (N + 1) s b * h b =
      ∑' x, D s x * Sum.elim (fun s' => ∑' b, iterDistAux D N s' b * h b) h x := by
  classical
  simp only [iterDistAux]
  simp_rw [← ENNReal.tsum_mul_right]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  simp_rw [mul_assoc]
  rw [ENNReal.tsum_mul_left]
  congr 1
  cases x with
  | inl s' => rfl
  | inr a =>
    simp only [Sum.elim_inr]
    rw [tsum_eq_single a (fun b hb => by simp [Ne.symm hb])]; simp

/-- Upper bound for payoffs by a superharmonic function on an invariant set. -/
theorem payoff_le (good : σ → Prop) (hgood : ∀ s s', good s → D s (.inl s') ≠ 0 → good s')
    (h : α → ℝ≥0∞) (V : σ → ℝ≥0∞) (hV : ∀ s, good s → stepPay D h V s ≤ V s) :
    ∀ N s, good s → ∑' b, iterDistAux D N s b * h b ≤ V s := by
  intro N
  induction N with
  | zero => intro s _; simp [iterDistAux]
  | succ N ih =>
    intro s hs
    rw [iterDistAux_payoff_succ]
    refine le_trans (tsum_le_tsum fun x => ?_) (hV s hs)
    cases x with
    | inl s' =>
      by_cases hD : D s (.inl s') = 0
      · simp [hD]
      · exact mul_le_mul_right (ih s' (hgood s s' hs hD)) _
    | inr a => exact le_rfl

/-- Lower bound for payoffs by a bounded subharmonic function on an invariant set. -/
theorem le_payoff_add (good : σ → Prop) (hgood : ∀ s s', good s → D s (.inl s') ≠ 0 → good s')
    (h : α → ℝ≥0∞) (V : σ → ℝ≥0∞) (M : ℝ≥0∞) (hM : ∀ s, good s → V s ≤ M)
    (hV : ∀ s, good s → V s ≤ stepPay D h V s) :
    ∀ N s, good s → V s ≤ ∑' b, iterDistAux D N s b * h b + M * runAux D N s := by
  intro N
  induction N with
  | zero => intro s hs; simp [iterDistAux, runAux, hM s hs]
  | succ N ih =>
    intro s hs
    refine (hV s hs).trans ?_
    rw [iterDistAux_payoff_succ, stepPay, runAux, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun x => ?_
    cases x with
    | inl s' =>
      by_cases hD : D s (.inl s') = 0
      · simp [hD]
      · simp only [Sum.elim_inl]
        rw [mul_left_comm, ← mul_add]; exact mul_le_mul_right (ih s' (hgood s s' hs hD)) _
    | inr a => simp

theorem payoff_iSup (h : α → ℝ≥0∞) (s : σ) :
    ∑' b, iterLim D s b * h b = ⨆ N, ∑' b, iterDistAux D N s b * h b := by
  unfold iterLim
  simp_rw [ENNReal.iSup_mul]
  exact tsum_iSup_of_monotone (fun N b => iterDistAux D N s b * h b)
    (fun b N M hNM => mul_le_mul_left (iterDistAux_monotone D s b hNM) _)

/-- **Expected payoff**: a bounded harmonic function on an invariant set equals the expected payoff, from any state
of the set from which the iteration terminates almost surely. -/
theorem payoff_eq (good : σ → Prop) (hgood : ∀ s s', good s → D s (.inl s') ≠ 0 → good s')
    (h : α → ℝ≥0∞) (V : σ → ℝ≥0∞) (M : ℝ≥0∞) (hMtop : M ≠ ⊤) (hM : ∀ s, good s → V s ≤ M)
    (hV : ∀ s, good s → V s = stepPay D h V s) (s : σ) (hs : good s) (hterm : ⨅ N, runAux D N s = 0) :
    ∑' b, iterLim D s b * h b = V s := by
  rw [payoff_iSup]
  apply le_antisymm
  · exact iSup_le fun N => payoff_le D good hgood h V (fun s hs => (hV s hs).ge) N s hs
  · have hlow : ∀ N, V s ≤ (⨆ N, ∑' b, iterDistAux D N s b * h b) + M * runAux D N s := fun N =>
      (le_payoff_add D good hgood h V M hM (fun s hs => (hV s hs).le) N s hs).trans
        (add_le_add (le_iSup (fun N => ∑' b, iterDistAux D N s b * h b) N) le_rfl)
    have : V s ≤ ⨅ N, ((⨆ N, ∑' b, iterDistAux D N s b * h b) + M * runAux D N s) := le_iInf hlow
    rwa [← ENNReal.add_iInf, ← ENNReal.mul_iInf (fun h => absurd h hMtop), hterm, mul_zero, add_zero] at this

/-- Almost-sure termination on an invariant set, from a uniform bound on the continuation probability. -/
theorem iInf_runAux_eq_zero_on (good : σ → Prop) (hgood : ∀ s s', good s → D s (.inl s') ≠ 0 → good s')
    (L : ℕ) (q : ℝ≥0∞) (hq1 : q < 1) (hL : ∀ s, good s → runAux D L s ≤ q) (s : σ) (hs : good s) :
    ⨅ N, runAux D N s = 0 := by
  have hadd : ∀ a s, good s → runAux D (a + L) s ≤ runAux D a s * q := by
    intro a
    induction a with
    | zero => intro s hs; simpa [runAux] using hL s hs
    | succ a ih =>
      intro s hs
      rw [show a + 1 + L = (a + L) + 1 by omega, runAux, runAux, ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun x => ?_
      cases x with
      | inl s' =>
        by_cases hD : D s (.inl s') = 0
        · simp [hD]
        · simpa [mul_assoc] using mul_le_mul_right (ih s' (hgood s s' hs hD)) (D s (.inl s'))
      | inr a => simp
  have hk : ∀ k s, good s → runAux D (k * L) s ≤ q ^ k := by
    intro k
    induction k with
    | zero => intro s _; simp [runAux]
    | succ k ih =>
      intro s hs
      rw [Nat.succ_mul]
      refine (hadd (k * L) s hs).trans ?_
      rw [pow_succ]; exact mul_le_mul_left (ih s hs) q
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1
  have h0 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := by exact_mod_cast hε
  obtain ⟨k, hkε⟩ := (ht.eventually (Iio_mem_nhds h0)).exists
  rw [zero_add]
  exact (iInf_le _ (k * L)).trans ((hk k s hs).trans (le_of_lt hkε))

/-! #### Forward visit masses -/

/-- The forward push of a mass `μ` on states through `k` continuing steps. -/
noncomputable def fwd (μ : σ → ℝ≥0∞) : ℕ → σ → ℝ≥0∞
  | 0 => μ
  | k + 1 => fun y => ∑' x, fwd μ k x * D x (.inl y)

theorem fwd_succ' (μ : σ → ℝ≥0∞) : ∀ k, fwd D (fwd D μ 1) k = fwd D μ (k + 1)
  | 0 => rfl
  | k + 1 => by
    funext y
    show ∑' x, fwd D (fwd D μ 1) k x * D x (.inl y) = ∑' x, fwd D μ (k + 1) x * D x (.inl y)
    rw [fwd_succ' μ k]

open Classical in
/-- **Forward–backward identity**: averaging the law within `N` iterations over a starting mass `μ` is the same as
summing, over the first `N` steps, the forward mass times the one-step stopping law. -/
theorem tsum_mul_iterDistAux (b : α) : ∀ (N : ℕ) (μ : σ → ℝ≥0∞),
    ∑' x, μ x * iterDistAux D N x b = ∑ k ∈ Finset.range N, ∑' x, fwd D μ k x * D x (.inr b)
  | 0, μ => by simp [iterDistAux]
  | N + 1, μ => by
    simp only [iterDistAux]
    have h1 : ∀ x, μ x * ∑' y, D x y * Sum.elim (fun s' => iterDistAux D N s' b) (fun a => if a = b then 1 else 0) y =
        ∑' s', μ x * D x (.inl s') * iterDistAux D N s' b + μ x * D x (.inr b) := by
      intro x
      rw [tsum_sum_type, mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      congr 1
      · exact tsum_congr fun s' => by simp [mul_assoc]
      · rw [tsum_eq_single b (fun a ha => by simp [ha])]; simp
    simp_rw [h1]
    rw [tsum_add, tsum_comm]
    have h2 : ∀ s', ∑' x, μ x * D x (.inl s') * iterDistAux D N s' b = fwd D μ 1 s' * iterDistAux D N s' b := by
      intro s'; rw [ENNReal.tsum_mul_right]; rfl
    simp_rw [h2]
    rw [tsum_mul_iterDistAux b N (fwd D μ 1), Finset.sum_range_succ']
    simp only [fwd_succ']
    rfl

/-- The limit version: `Σ_x μ(x) · law(x, b) = Σ_k Σ_x (forward mass at step k)(x) · P(stop at b | x)`. -/
theorem tsum_mul_iterLim (b : α) (μ : σ → ℝ≥0∞) :
    ∑' x, μ x * iterLim D x b = ∑' k, ∑' x, fwd D μ k x * D x (.inr b) := by
  unfold iterLim
  simp_rw [ENNReal.mul_iSup]
  rw [tsum_iSup_of_monotone (fun N x => μ x * iterDistAux D N x b)
    (fun x N M h => mul_le_mul_right (iterDistAux_monotone D x b h) _), ENNReal.tsum_eq_iSup_nat]
  congr 1; funext N
  exact tsum_mul_iterDistAux D b N μ

/-! #### Almost-sure termination -/

theorem runAux_le_one (hD : ∀ s, ∑' x, D s x ≤ 1) : ∀ N s, runAux D N s ≤ 1
  | 0, s => by rw [runAux]
  | N + 1, s => by
    rw [runAux]
    refine (tsum_le_tsum fun x => ?_).trans (hD s)
    cases x with
    | inl s' => simpa using mul_le_mul_right (runAux_le_one hD N s') (D s (.inl s'))
    | inr a => simp

/-- `P(running after a + b iterations) ≤ P(running after a) · sup P(running after b more)`. -/
theorem runAux_add_le (c : ℕ) (q : ℝ≥0∞) (hq : ∀ s, runAux D c s ≤ q) :
    ∀ a s, runAux D (a + c) s ≤ runAux D a s * q
  | 0, s => by simpa [runAux] using hq s
  | a + 1, s => by
    rw [show a + 1 + c = (a + c) + 1 by omega, runAux, runAux, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun x => ?_
    cases x with
    | inl s' => simpa [mul_assoc] using mul_le_mul_right (runAux_add_le c q hq a s') (D s (.inl s'))
    | inr a => simp

/-- If from every state the iteration stops within `L` iterations with probability at least `1 − q`, `q < 1`, it
stops almost surely. -/
theorem iInf_runAux_eq_zero (L : ℕ) (q : ℝ≥0∞) (hq1 : q < 1) (hL : ∀ s, runAux D L s ≤ q) (s : σ) :
    ⨅ N, runAux D N s = 0 := by
  have hk : ∀ k s, runAux D (k * L) s ≤ q ^ k := by
    intro k
    induction k with
    | zero => intro s; simp [runAux]
    | succ k ih =>
      intro s
      rw [Nat.succ_mul]
      refine (runAux_add_le D L q hL (k * L) s).trans ?_
      rw [pow_succ]; exact mul_le_mul_left (ih s) q
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) (zero_le)
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1
  have h0 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := by exact_mod_cast hε
  obtain ⟨k, hkε⟩ := (ht.eventually (Iio_mem_nhds h0)).exists
  rw [zero_add]
  exact (iInf_le _ (k * L)).trans ((hk k s).trans (le_of_lt hkε))

/-! #### Costs -/

/-- The one-step operator for costs: one iteration's cost `K s`, plus the cost from the next state. -/
noncomputable def costOp (K : σ → ℝ≥0∞) (Φ : σ → ℝ≥0∞) (s : σ) : ℝ≥0∞ :=
  K s + ∑' x, D s x * Sum.elim Φ (fun _ => 0) x

theorem iterCostAux_succ (K : σ → ℝ≥0∞) (N : ℕ) (s : σ) :
    iterCostAux D K (N + 1) s = costOp D K (iterCostAux D K N) s := rfl

/-- The expected cost of an iteration. -/
noncomputable def iterCostLim (K : σ → ℝ≥0∞) (s : σ) : ℝ≥0∞ := ⨆ N, iterCostAux D K N s

theorem iterCostAux_mono_succ (K : σ → ℝ≥0∞) : ∀ N s, iterCostAux D K N s ≤ iterCostAux D K (N + 1) s
  | 0, s => by rw [iterCostAux]; exact zero_le
  | N + 1, s => by
    rw [iterCostAux_succ, iterCostAux_succ]
    unfold costOp
    gcongr with x
    cases x with
    | inl s' => exact iterCostAux_mono_succ K N s'
    | inr a => exact le_rfl

theorem iterCostAux_monotone (K : σ → ℝ≥0∞) (s : σ) : Monotone (fun N => iterCostAux D K N s) :=
  monotone_nat_of_le_succ fun N => iterCostAux_mono_succ D K N s

/-- Fixpoint equation for costs. -/
theorem iterCostLim_fix (K : σ → ℝ≥0∞) (s : σ) : iterCostLim D K s = costOp D K (iterCostLim D K) s := by
  apply le_antisymm
  · refine iSup_le fun N => ?_
    cases N with
    | zero => rw [iterCostAux]; exact zero_le
    | succ N =>
      rw [iterCostAux_succ]
      unfold costOp
      gcongr with x
      cases x with
      | inl s' => exact le_iSup (fun N => iterCostAux D K N s') N
      | inr a => exact le_rfl
  · unfold costOp iterCostLim
    have : ∀ x : σ ⊕ α, D s x * Sum.elim (fun s' => ⨆ N, iterCostAux D K N s') (fun _ => 0) x =
        ⨆ N, D s x * Sum.elim (fun s' => iterCostAux D K N s') (fun _ => 0) x := by
      intro x
      cases x with
      | inl s' => exact ENNReal.mul_iSup _ _
      | inr a => simp
    simp_rw [this]
    rw [tsum_iSup_of_monotone, ENNReal.add_iSup]
    · refine iSup_le fun N => ?_
      exact le_iSup_of_le (f := fun N => iterCostAux D K N s) (N + 1) le_rfl
    · intro x N M hNM
      cases x with
      | inl s' => exact mul_le_mul_right (iterCostAux_monotone D K s' hNM) _
      | inr a => exact le_rfl

/-- **Ranked iterations, costs**: the expected cost is the unique solution of the cost fixpoint equation. -/
theorem iterCostLim_eq_of_ranked (K : σ → ℝ≥0∞) (rank : σ → ℕ)
    (hrank : ∀ s s', D s (.inl s') ≠ 0 → rank s' < rank s)
    (Φ : σ → ℝ≥0∞) (hΦ : ∀ s, Φ s = costOp D K Φ s) (s : σ) : iterCostLim D K s = Φ s := by
  suffices h : ∀ n s, rank s < n → iterCostLim D K s = Φ s from h _ s (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro s hs; omega
  | succ n ih =>
    intro s hs
    rw [iterCostLim_fix, hΦ]
    unfold costOp
    congr 1
    refine tsum_congr fun x => ?_
    cases x with
    | inl s' =>
      by_cases hD : D s (.inl s') = 0
      · simp [hD]
      · simp [ih s' (by have := hrank s s' hD; omega)]
    | inr a => rfl

/-- **Cost bound by a potential function** (Park induction for costs). -/
theorem iterCost_le_of_super (K Φ : σ → ℝ≥0∞) (hΦ : ∀ s, costOp D K Φ s ≤ Φ s) (s : σ) :
    ⨆ N, iterCostAux D K N s ≤ Φ s := by
  have : ∀ N s, iterCostAux D K N s ≤ Φ s := by
    intro N
    induction N with
    | zero => intro s; rw [iterCostAux]; exact zero_le
    | succ N ih =>
      intro s
      rw [iterCostAux_succ]
      refine le_trans ?_ (hΦ s)
      unfold costOp
      gcongr with x
      cases x with
      | inl s' => exact ih s'
      | inr a => exact le_rfl
  exact iSup_le fun N => this N s

end Iter

theorem tsum_unit (f : Unit → ℝ≥0∞) : ∑' u, f u = f () := by
  rw [tsum_eq_single ()]; intro u hu; exact absurd (Subsingleton.elim u ()) hu

/-! ### Total probability -/

theorem iterDistAux_mass_le_one {σ α : Type} (D : σ → σ ⊕ α → ℝ≥0∞) (hD : ∀ s, ∑' x, D s x ≤ 1) :
    ∀ N s, ∑' b, iterDistAux D N s b ≤ 1
  | 0, s => by simp [iterDistAux]
  | N + 1, s => by
    classical
    simp only [iterDistAux]
    rw [tsum_comm]
    refine le_trans (tsum_le_tsum fun x => ?_) (hD s)
    rw [ENNReal.tsum_mul_left]
    refine mul_le_of_le_one_right' ?_
    cases x with
    | inl s' => exact iterDistAux_mass_le_one D hD N s'
    | inr a =>
      simp only [Sum.elim_inr]
      rw [tsum_eq_single a (fun i hi => by simp [Ne.symm hi])]; simp

/-- Every program is a sub-probability distribution. -/
theorem mass_le_one : ∀ {α : Type} (p : Rand α), p.mass ≤ 1
  | _, .pure a => by
    have := tsum_dist_pure_mul a (fun _ => (1 : ℝ≥0∞))
    simp only [mul_one] at this
    simp [mass, this]
  | _, .coin => by simp [mass, dist_coin, tsum_fintype]
  | _, .work c s => by simp [mass, dist_work]
  | _, .bind p k => by
    simp only [mass, dist_bind]
    rw [tsum_comm]
    refine le_trans (tsum_le_tsum fun a => ?_) (mass_le_one p)
    rw [ENNReal.tsum_mul_left]
    exact mul_le_of_le_one_right' (mass_le_one (k a))
  | _, .iter s f => by
    simp only [mass, dist_iter]
    rw [tsum_iSup_of_monotone _ fun b => iterDistAux_monotone _ s b]
    exact iSup_le fun N => iterDistAux_mass_le_one _ (fun s => mass_le_one (f s)) N s

theorem dist_le_one {α : Type} (p : Rand α) (a : α) : p.dist a ≤ 1 :=
  le_trans (le_tsum (fun b => p.dist b) a) (mass_le_one p)

/-! ### Loops -/

section Loop

variable {α : Type}

/-- The body of `loop p`. -/
def loopBody (p : Rand (Option α)) : Rand (Unit ⊕ α) :=
  .bind p fun o => .pure (match o with | none => .inl () | some a => .inr a)

theorem loop_eq (p : Rand (Option α)) : loop p = .iter () fun _ => loopBody p := rfl

theorem loopBody_dist (p : Rand (Option α)) (x : Unit ⊕ α) :
    (loopBody p).dist x = Sum.elim (fun _ => p.dist none) (fun a => p.dist (some a)) x := by
  classical
  rw [loopBody, dist_bind]
  cases x with
  | inl u =>
    rw [tsum_eq_single none]
    · simp [dist_pure]
    · intro o ho
      cases o with
      | none => exact absurd rfl ho
      | some a => simp [dist_pure]
  | inr a =>
    rw [tsum_eq_single (some a)]
    · simp [dist_pure]
    · intro o ho
      cases o with
      | none => simp [dist_pure]
      | some a' =>
        have : a' ≠ a := fun h => ho (by rw [h])
        simp [dist_pure, this]

theorem loopBody_cost (e : ℕ) (p : Rand (Option α)) : (loopBody p).cost e = p.cost e := by
  rw [loopBody, cost_bind]; simp [cost_pure]

/-- The one-iteration law of `loop p`. -/
noncomputable def loopD (p : Rand (Option α)) : Unit → Unit ⊕ α → ℝ≥0∞ :=
  fun _ x => Sum.elim (fun _ => p.dist none) (fun a => p.dist (some a)) x

theorem loopD_eq (p : Rand (Option α)) : (fun (s : Unit) x => ((fun _ => loopBody p) s).dist x) = loopD p := by
  funext s x; exact loopBody_dist p x

theorem loop_iterDistAux (p : Rand (Option α)) (a : α) :
    ∀ N, iterDistAux (loopD p) N () a = p.dist (some a) * ∑ k ∈ Finset.range N, p.dist none ^ k := by
  classical
  intro N
  induction N with
  | zero => simp [iterDistAux]
  | succ N ih =>
    rw [iterDistAux, tsum_sum_type, tsum_unit]
    simp only [loopD, Sum.elim_inl, Sum.elim_inr]
    rw [ih, tsum_eq_single a (fun a' ha' => by simp [ha'])]
    simp only [ite_true, mul_one]
    rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- **Loop law**: `loop p` returns `a` with probability `p(some a) / (1 − p(none))`. -/
theorem dist_loop (p : Rand (Option α)) (a : α) :
    (loop p).dist a = p.dist (some a) * (1 - p.dist none)⁻¹ := by
  rw [loop_eq, dist_iter, loopD_eq]
  simp_rw [loop_iterDistAux p a]
  rw [← ENNReal.mul_iSup, ← ENNReal.tsum_geometric, ENNReal.tsum_eq_iSup_nat]

theorem loop_iterCostAux (e : ℕ) (p : Rand (Option α)) :
    ∀ N, iterCostAux (loopD p) (fun _ => p.cost e) N () = p.cost e * ∑ k ∈ Finset.range N, p.dist none ^ k := by
  intro N
  induction N with
  | zero => simp [iterCostAux]
  | succ N ih =>
    rw [iterCostAux, tsum_sum_type, tsum_unit]
    simp only [loopD, Sum.elim_inl, Sum.elim_inr, mul_zero, tsum_zero, add_zero]
    rw [ih, Finset.sum_range_succ', pow_zero, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

/-- **Loop cost**: the body's cost times the expected number of rounds `1 / (1 − p(none))`. -/
theorem cost_loop (e : ℕ) (p : Rand (Option α)) : (loop p).cost e = p.cost e * (1 - p.dist none)⁻¹ := by
  rw [loop_eq, cost_iter, loopD_eq]
  simp_rw [loopBody_cost]
  simp_rw [loop_iterCostAux e p]
  rw [← ENNReal.mul_iSup, ← ENNReal.tsum_geometric, ENNReal.tsum_eq_iSup_nat]

end Loop

end Rand

end RegularSampling
