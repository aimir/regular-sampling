/-
  The configuration model on a degree sequence, d- and l-switchings, and the switching samplers FB (fallback) and
  FB′ (hand-off) of full_proof.md Part III, as instances of the generic f/b-rejection sampler (Lemma CPROB).
-/
import RegularSampling.Sampler.Switching
import RegularSampling.Graph.Exposure

namespace RegularSampling

open scoped ENNReal

/-- A degree sequence `y` on a vertex set `R ⊆ Fin n`. -/
structure DegSeq (n : ℕ) where
  R : Finset (Fin n)
  y : Fin n → ℕ

namespace DegSeq

variable {n : ℕ} (D : DegSeq n)

/-! ### The configuration model -/

/-- The owners of the points, in order: `y j` copies of each `j ∈ R`. -/
def ownerList : List (Fin n) := (D.R.sort (· ≤ ·)).flatMap fun j => List.replicate (D.y j) j

/-- The number of points `M = Σ_{j ∈ R} y_j`. -/
def M : ℕ := D.ownerList.length

/-- The vertex a point belongs to. -/
def owner (p : Fin D.M) : Fin n := D.ownerList.get p

/-- A pairing is a fixed-point-free involution of the points; other maps are not in `pairings`. -/
abbrev Pairing := Fin D.M → Fin D.M

open Classical in
/-- All pairings of the points. -/
noncomputable def pairings : Finset D.Pairing :=
  Finset.univ.filter fun π => ∀ p, π (π p) = p ∧ π p ≠ p

open Classical in
/-- The number of points at `u` paired with points at `v` (for `u = v`, twice the number of loops at `u`). -/
noncomputable def mult (π : D.Pairing) (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun p => D.owner p = u ∧ D.owner (π p) = v).card

open Classical in
/-- The number `ℓ` of loop pairs. -/
noncomputable def loops (π : D.Pairing) : ℕ :=
  (Finset.univ.filter fun p => D.owner p = D.owner (π p)).card / 2

open Classical in
/-- The number `j` of vertex pairs joined by exactly two pairs. -/
noncomputable def doubles (π : D.Pairing) : ℕ :=
  (Finset.univ.filter fun uv : Fin n × Fin n => uv.1 < uv.2 ∧ D.mult π uv.1 uv.2 = 2).card

open Classical in
/-- The (multi)graph of a pairing, as a simple adjacency matrix. -/
noncomputable def graphOf (π : D.Pairing) : Fin n → Fin n → Bool :=
  fun u v => decide (u ≠ v ∧ 0 < D.mult π u v)

/-- The simple graphs on `R` with degrees `y`. -/
noncomputable def graphs : Finset (Fin n → Fin n → Bool) := DegSeqGraphs D.R D.y

/-! ### Quantities of Part III (as natural numbers and integers) -/

/-- `M₂ = Σ y_j (y_j − 1)`. -/
def M2 : ℕ := ∑ j ∈ D.R, D.y j * (D.y j - 1)

/-- `Δ = max y_j`. -/
def maxDeg : ℕ := D.R.sup D.y

/-- `Σ [y_j]₂²`. -/
def sumSq : ℕ := ∑ j ∈ D.R, (D.y j * (D.y j - 1)) ^ 2

/-- `⌈log m⌉` replaced by `⌊log₂ m⌋ + 1 ≥ ln m`. -/
def logm : ℕ := Nat.log 2 D.R.card + 1

/-- The cap on doubles, `J = ⌈M₂²/M²⌉ + log m`. -/
def capJ : ℕ := (D.M2 ^ 2 + D.M ^ 2 - 1) / D.M ^ 2 + D.logm

/-- The cap on loops, `L₀ = ⌈4λ₁⌉ + log m` with `λ₁ = M₂ / (2(M − 1))`. -/
def capL : ℕ := (2 * D.M2 + D.M - 2) / (D.M - 1) + D.logm

/-- `b̲_D(j') = M₂² − Σ[y]₂² − 3MΔ⁴ − 4MΔ³ − 24 j' Δ M₂` (Lemma FB-B), clamped at 0. -/
def bloD (j' : ℕ) : ℕ :=
  ((D.M2 : ℤ) ^ 2 - D.sumSq - 3 * D.M * D.maxDeg ^ 4 - 4 * D.M * D.maxDeg ^ 3 - 24 * j' * D.maxDeg * D.M2).toNat

/-- `b̲_L(ℓ', j) = (M₂ − ℓ'Δ²)M − 4jM − 8jΔM − 6ΔM₂ − 2ℓ'M₂ − 4jM₂ − 2Δ²M₂` (Lemma FB-L), clamped at 0. -/
def bloL (l' j : ℕ) : ℕ :=
  (((D.M2 : ℤ) - l' * D.maxDeg ^ 2) * D.M - 4 * j * D.M - 8 * j * D.maxDeg * D.M - 6 * D.maxDeg * D.M2
    - 2 * l' * D.M2 - 4 * j * D.M2 - 2 * D.maxDeg ^ 2 * D.M2).toNat

/-! ### Switchings -/

/-- Re-pair the listed point pairs, keeping all other pairs of `π`. -/
def repair (π : D.Pairing) (pairs : List (Fin D.M × Fin D.M)) : D.Pairing :=
  fun p => match pairs.find? (fun ab => ab.1 = p ∨ ab.2 = p) with
    | some ab => if ab.1 = p then ab.2 else ab.1
    | none => π p

/-- d-switching slots `(p₁, p₃, p₅, p₇)`: `(p₁, p₃)` is a labelled double (two pairs `p₁p₂`, `p₃p₄` joining the same
two vertices `u = w(p₁) = w(p₃)` and `v`), and `p₅`, `p₇` are arbitrary points. There are `4jM²` of them. -/
abbrev DSlot := Fin D.M × Fin D.M × Fin D.M × Fin D.M

open Classical in
noncomputable def dslots (π : D.Pairing) : Finset D.DSlot :=
  Finset.univ.filter fun z =>
    z.1 ≠ z.2.1 ∧ D.owner z.1 = D.owner z.2.1 ∧ D.owner (π z.1) = D.owner (π z.2.1) ∧
      D.owner z.1 ≠ D.owner (π z.1) ∧ D.mult π (D.owner z.1) (D.owner (π z.1)) = 2

/-- Validity of a d-switching (III.1): `u, v, w₅, w₆, w₇, w₈` distinct, `p₅p₆` and `p₇p₈` single edges, and
`uw₅, uw₇, vw₆, vw₈` non-edges. -/
def dvalid (π : D.Pairing) (z : D.DSlot) : Prop :=
  let p₁ := z.1; let p₅ := z.2.2.1; let p₇ := z.2.2.2
  let u := D.owner p₁; let v := D.owner (π p₁)
  let w₅ := D.owner p₅; let w₆ := D.owner (π p₅); let w₇ := D.owner p₇; let w₈ := D.owner (π p₇)
  [u, v, w₅, w₆, w₇, w₈].Nodup ∧ D.mult π w₅ w₆ = 1 ∧ D.mult π w₇ w₈ = 1 ∧
    D.mult π u w₅ = 0 ∧ D.mult π u w₇ = 0 ∧ D.mult π v w₆ = 0 ∧ D.mult π v w₈ = 0

open Classical in
/-- The d-switching `{p₁p₂, p₃p₄, p₅p₆, p₇p₈} → {p₁p₅, p₃p₇, p₂p₆, p₄p₈}`, or `none` if the slot is invalid. -/
noncomputable def dmove (π : D.Pairing) (z : D.DSlot) : Option D.Pairing :=
  if D.dvalid π z then
    some (D.repair π [(z.1, z.2.2.1), (z.2.1, z.2.2.2), (π z.1, π z.2.2.1), (π z.2.1, π z.2.2.2)])
  else none

/-- l-switching slots `(p₁, p₃, p₅)`: `p₁` lies in a loop (an oriented loop `(p₁, p₂)`), `p₃`, `p₅` arbitrary.
There are `2ℓM²` of them. -/
abbrev LSlot := Fin D.M × Fin D.M × Fin D.M

open Classical in
noncomputable def lslots (π : D.Pairing) : Finset D.LSlot :=
  Finset.univ.filter fun z => D.owner z.1 = D.owner (π z.1)

/-- Validity of an l-switching (III.1): `v, w₃, w₄, w₅, w₆` distinct, `p₃p₄` and `p₅p₆` single edges, and
`vw₃, vw₅, w₄w₆` non-edges. -/
def lvalid (π : D.Pairing) (z : D.LSlot) : Prop :=
  let v := D.owner z.1
  let w₃ := D.owner z.2.1; let w₄ := D.owner (π z.2.1); let w₅ := D.owner z.2.2; let w₆ := D.owner (π z.2.2)
  [v, w₃, w₄, w₅, w₆].Nodup ∧ D.mult π w₃ w₄ = 1 ∧ D.mult π w₅ w₆ = 1 ∧
    D.mult π v w₃ = 0 ∧ D.mult π v w₅ = 0 ∧ D.mult π w₄ w₆ = 0

open Classical in
/-- The l-switching `{p₁p₂, p₃p₄, p₅p₆} → {p₁p₃, p₂p₅, p₄p₆}`, or `none` if the slot is invalid. -/
noncomputable def lmove (π : D.Pairing) (z : D.LSlot) : Option D.Pairing :=
  if D.lvalid π z then
    some (D.repair π [(z.1, z.2.1), (π z.1, z.2.2), (π z.2.1, π z.2.2)])
  else none

/-- Declared work of one switching step: computing the inverse-switching count `b` enumerates `O(M⁴)` tuples. -/
def switchWork : ℕ := (D.M + 1) ^ 6

/-! ### The samplers -/

open Classical in
/-- **FB** (III.3): fail unless the pairing has no loops, no multiplicity ≥ 3 and at most `J` doubles; then remove the
doubles by d-switchings with f/b-rejection. Strata: `some j` (j doubles) for loop-free pairings of multiplicity
≤ 2, and `none` otherwise. -/
noncomputable def fbSystem : SwitchSystem D.Pairing D.DSlot (Option ℕ) where
  states := D.pairings
  stratum π := if D.loops π = 0 ∧ ∀ u w, D.mult π u w ≤ 2 then some (D.doubles π) else none
  strata := (Finset.range (D.capJ + 1)).image some
  rank t := t.getD 0
  initial t := match t with | some j => decide (j ≤ D.capJ) | none => false
  final t := decide (t = some 0)
  slots := D.dslots
  move := D.dmove
  fbar t := 4 * t.getD 0 * D.M ^ 2
  blo t t' := match t, t' with
    | some j, some j' => if j' + 1 = j then D.bloD j' else 0
    | _, _ => 0
  stepWork := D.switchWork
  stepSize := D.M + 1

/-- FB′'s slots: l-switchings while there are loops, then d-switchings. -/
abbrev PSlot := D.LSlot ⊕ D.DSlot

open Classical in
/-- **FB′** (III.3): fail unless the pairing has at most one loop per vertex, no non-loop multiplicity ≥ 3, at most
`L₀` loops and at most `J` doubles; then remove the loops by l-switchings, then the doubles by d-switchings, with
f/b-rejection. Strata: `some (ℓ, j)`, and `none` outside the allowed class. -/
noncomputable def fbpSystem : SwitchSystem D.Pairing D.PSlot (Option (ℕ × ℕ)) where
  states := D.pairings
  stratum π := if (∀ u, D.mult π u u ≤ 2) ∧ (∀ u w, u ≠ w → D.mult π u w ≤ 2) then
      some (D.loops π, D.doubles π) else none
  strata := ((Finset.range (D.capL + 1)) ×ˢ (Finset.range (D.capJ + 1))).image some
  rank t := (t.getD (0, 0)).1 + (t.getD (0, 0)).2
  initial t := match t with | some (l, j) => decide (l ≤ D.capL ∧ j ≤ D.capJ) | none => false
  final t := decide (t = some (0, 0))
  slots π := if 0 < D.loops π then (D.lslots π).map Function.Embedding.inl
    else (D.dslots π).map Function.Embedding.inr
  move π z := match z with
    | .inl z => D.lmove π z
    | .inr z => D.dmove π z
  fbar t := match t with
    | some (l, j) => if 0 < l then 2 * l * D.M ^ 2 else 4 * j * D.M ^ 2
    | none => 0
  blo t t' := match t, t' with
    | some (l, j), some (l', j') =>
      if 0 < l ∧ l' + 1 = l ∧ j' = j then D.bloL l' j
      else if l = 0 ∧ l' = 0 ∧ j' + 1 = j then D.bloD j'
      else 0
    | _, _ => 0
  stepWork := D.switchWork
  stepSize := D.M + 1

/-- One FB run, as a graph on `R`. -/
noncomputable def fbGraph : Rand (Option (Fin n → Fin n → Bool)) :=
  Rand.map (Option.map D.graphOf) D.fbSystem.run

/-- One FB′ run, as a graph on `R`. -/
noncomputable def fbpGraph : Rand (Option (Fin n → Fin n → Bool)) :=
  Rand.map (Option.map D.graphOf) D.fbpSystem.run

/-- FB's per-graph output probability `c = σ(simple) · Π y_j!` (Lemma CPROB). -/
noncomputable def cFB : ℚ := D.fbSystem.sigma (some 0) * ∏ j ∈ D.R, ((D.y j).factorial : ℚ)

/-- FB′'s per-graph output probability. -/
noncomputable def cFBp : ℚ := D.fbpSystem.sigma (some (0, 0)) * ∏ j ∈ D.R, ((D.y j).factorial : ℚ)

/-- The average degree `M / m`. -/
noncomputable def avgDeg : ℝ := (D.M : ℝ) / D.R.card

/-! ### Skeleton leaves -/

/-! ### The hypotheses of Lemma CPROB for FB and FB′ -/

theorem fb_init : ∀ t, D.fbSystem.initial t = true → t ∈ D.fbSystem.strata := by
  intro t ht
  cases t with
  | none => simp [fbSystem] at ht
  | some j =>
    simp only [fbSystem, decide_eq_true_eq] at ht
    simpa [fbSystem] using ht

theorem fbp_init : ∀ t, D.fbpSystem.initial t = true → t ∈ D.fbpSystem.strata := by
  intro t ht
  rcases t with _ | ⟨l, j⟩
  · simp [fbpSystem] at ht
  · simp only [fbpSystem, decide_eq_true_eq] at ht
    simpa [fbpSystem] using ht

/-- **Slot counts of FB** (III.1): a pairing with `j ≥ 1` doubles (no loops, multiplicity ≤ 2) has `4jM²` d-slots. -/
theorem fb_slots : ∀ x ∈ D.fbSystem.states, D.fbSystem.stratum x ∈ D.fbSystem.strata →
    D.fbSystem.final (D.fbSystem.stratum x) = false →
    (D.fbSystem.slots x).card = D.fbSystem.fbar (D.fbSystem.stratum x) := by
  sorry

/-- **d-switchings move down one stratum** (III.1). -/
theorem fb_move : ∀ x ∈ D.fbSystem.states, D.fbSystem.stratum x ∈ D.fbSystem.strata →
    D.fbSystem.final (D.fbSystem.stratum x) = false →
    ∀ z ∈ D.fbSystem.slots x, ∀ x', D.fbSystem.move x z = some x' →
      x' ∈ D.fbSystem.states ∧ D.fbSystem.stratum x' ∈ D.fbSystem.strata ∧
        D.fbSystem.rank (D.fbSystem.stratum x') < D.fbSystem.rank (D.fbSystem.stratum x) := by
  sorry

/-- **Lemma FB-B** (III.1): `b̲_D(j′)` is a lower bound on the number of d-switchings landing on a pairing with `j′`
doubles. -/
theorem fb_blo : ∀ x' ∈ D.fbSystem.states, D.fbSystem.stratum x' ∈ D.fbSystem.strata →
    ∀ t ∈ D.fbSystem.strata, D.fbSystem.final t = false →
      D.fbSystem.blo t (D.fbSystem.stratum x') ≤ D.fbSystem.bcount t x' := by
  sorry

/-- **Slot counts of FB′** (III.1): `2ℓM²` l-slots while there are loops, then `4jM²` d-slots. -/
theorem fbp_slots : ∀ x ∈ D.fbpSystem.states, D.fbpSystem.stratum x ∈ D.fbpSystem.strata →
    D.fbpSystem.final (D.fbpSystem.stratum x) = false →
    (D.fbpSystem.slots x).card = D.fbpSystem.fbar (D.fbpSystem.stratum x) := by
  sorry

/-- **l- and d-switchings move down one stratum** (III.1). -/
theorem fbp_move : ∀ x ∈ D.fbpSystem.states, D.fbpSystem.stratum x ∈ D.fbpSystem.strata →
    D.fbpSystem.final (D.fbpSystem.stratum x) = false →
    ∀ z ∈ D.fbpSystem.slots x, ∀ x', D.fbpSystem.move x z = some x' →
      x' ∈ D.fbpSystem.states ∧ D.fbpSystem.stratum x' ∈ D.fbpSystem.strata ∧
        D.fbpSystem.rank (D.fbpSystem.stratum x') < D.fbpSystem.rank (D.fbpSystem.stratum x) := by
  sorry

/-- **Lemmas FB-L and FB-B** (III.1) for FB′'s inverse counts. -/
theorem fbp_blo : ∀ x' ∈ D.fbpSystem.states, D.fbpSystem.stratum x' ∈ D.fbpSystem.strata →
    ∀ t ∈ D.fbpSystem.strata, D.fbpSystem.final t = false →
      D.fbpSystem.blo t (D.fbpSystem.stratum x') ≤ D.fbpSystem.bcount t x' := by
  sorry

/-! ### Simple pairings and graphs -/

/-- A pairing in FB's final stratum (no loops, no multiple pairs) gives a simple graph with degrees `y`. -/
theorem final_graphOf_mem : ∀ π ∈ D.pairings, D.fbSystem.stratum π = some 0 → D.graphOf π ∈ D.graphs := by
  sorry

/-- **Each simple graph comes from `Π y_j!` pairings** (the points at each vertex can be matched to its neighbours in
`y_j!` ways). -/
theorem card_final_graphOf : ∀ H ∈ D.graphs,
    (D.pairings.filter fun π => D.fbSystem.stratum π = some 0 ∧ D.graphOf π = H).card = ∏ j ∈ D.R, (D.y j).factorial := by
  sorry

/-- FB and FB′ have the same final pairings (the simple ones). -/
theorem fbp_final_iff : ∀ π ∈ D.pairings, D.fbpSystem.stratum π = some (0, 0) ↔ D.fbSystem.stratum π = some 0 := by
  sorry

/-! ### CPROB for FB and FB′, and termination -/

theorem graph_dist_of_run [DecidableEq τ] (S : SwitchSystem D.Pairing ζ τ) (t₀ : τ) (σ : ℚ)
    (hrun : ∀ π, S.run.dist (some π) =
      if π ∈ D.pairings ∧ S.stratum π = t₀ then ENNReal.ofReal σ else 0)
    (hfin : ∀ π ∈ D.pairings, S.stratum π = t₀ ↔ D.fbSystem.stratum π = some 0)
    (H : Fin n → Fin n → Bool) :
    (Rand.map (Option.map D.graphOf) S.run).dist (some H) =
      if H ∈ D.graphs then ENNReal.ofReal (((σ * ∏ j ∈ D.R, ((D.y j).factorial : ℚ) : ℚ)) : ℝ) else 0 := by
  classical
  rw [Rand.dist_map_eq, tsum_option]
  simp only [Option.map_none, reduceCtorEq, ↓reduceIte, zero_add, Option.map_some, Option.some.injEq]
  have hterm : ∀ π, (if D.graphOf π = H then S.run.dist (some π) else 0) =
      if π ∈ D.pairings.filter (fun π => D.fbSystem.stratum π = some 0 ∧ D.graphOf π = H)
        then ENNReal.ofReal σ else 0 := by
    intro π
    rw [hrun]
    by_cases hp : π ∈ D.pairings
    · by_cases hg : D.graphOf π = H
      · simp [hp, hg, hfin π hp]
      · simp [hg]
    · simp [hp]
  simp_rw [hterm]
  rw [tsum_fintype, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hH
  · rw [card_final_graphOf D H hH]
    have hcast : (((σ * ∏ j ∈ D.R, ((D.y j).factorial : ℚ) : ℚ)) : ℝ) =
        (σ : ℝ) * ((∏ j ∈ D.R, (D.y j).factorial : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, ENNReal.ofReal_mul' (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]
  · have : D.pairings.filter (fun π => D.fbSystem.stratum π = some 0 ∧ D.graphOf π = H) = ∅ := by
      ext π
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hp hs hg
      exact hH (hg ▸ final_graphOf_mem D π hp hs)
    rw [this]; simp

/-- **CPROB for FB.** One FB run outputs each simple graph on `R` with degrees `y` with probability exactly `cFB`,
and outputs nothing else. -/
theorem fbGraph_dist (H : Fin n → Fin n → Bool) :
    D.fbGraph.dist (some H) = if H ∈ D.graphs then ENNReal.ofReal D.cFB else 0 := by
  have hrun : ∀ π, D.fbSystem.run.dist (some π) =
      if π ∈ D.pairings ∧ D.fbSystem.stratum π = some 0 then ENNReal.ofReal (D.fbSystem.sigma (some 0)) else 0 := by
    intro π
    rw [D.fbSystem.run_dist D.fb_init D.fb_slots D.fb_move D.fb_blo π]
    have hfin : D.fbSystem.final (D.fbSystem.stratum π) = true ↔ D.fbSystem.stratum π = some 0 := by
      simp [fbSystem]
    by_cases hp : π ∈ D.pairings
    · by_cases hs : D.fbSystem.stratum π = some 0
      · have h1 : π ∈ D.fbSystem.states ∧ D.fbSystem.stratum π ∈ D.fbSystem.strata ∧
            D.fbSystem.final (D.fbSystem.stratum π) = true := ⟨hp, by rw [hs]; simp [fbSystem], hfin.2 hs⟩
        rw [if_pos h1, if_pos ⟨hp, hs⟩, hs]
      · rw [if_neg (fun h => hs (hfin.1 h.2.2)), if_neg (fun h => hs h.2)]
    · rw [if_neg (fun h => hp h.1), if_neg (fun h => hp h.1)]
  rw [fbGraph, graph_dist_of_run D D.fbSystem (some 0) _ hrun (fun π _ => Iff.rfl), cFB]

/-- **CPROB for FB′.** -/
theorem fbpGraph_dist (H : Fin n → Fin n → Bool) :
    D.fbpGraph.dist (some H) = if H ∈ D.graphs then ENNReal.ofReal D.cFBp else 0 := by
  have hrun : ∀ π, D.fbpSystem.run.dist (some π) =
      if π ∈ D.pairings ∧ D.fbpSystem.stratum π = some (0, 0) then
        ENNReal.ofReal (D.fbpSystem.sigma (some (0, 0))) else 0 := by
    intro π
    rw [D.fbpSystem.run_dist D.fbp_init D.fbp_slots D.fbp_move D.fbp_blo π]
    have hfin : D.fbpSystem.final (D.fbpSystem.stratum π) = true ↔ D.fbpSystem.stratum π = some (0, 0) := by
      simp [fbpSystem]
    by_cases hp : π ∈ D.pairings
    · by_cases hs : D.fbpSystem.stratum π = some (0, 0)
      · have h1 : π ∈ D.fbpSystem.states ∧ D.fbpSystem.stratum π ∈ D.fbpSystem.strata ∧
            D.fbpSystem.final (D.fbpSystem.stratum π) = true := ⟨hp, by rw [hs]; simp [fbpSystem], hfin.2 hs⟩
        rw [if_pos h1, if_pos ⟨hp, hs⟩, hs]
      · rw [if_neg (fun h => hs (hfin.1 h.2.2)), if_neg (fun h => hs h.2)]
    · rw [if_neg (fun h => hp h.1), if_neg (fun h => hp h.1)]
  rw [fbpGraph, graph_dist_of_run D D.fbpSystem (some (0, 0)) _ hrun (D.fbp_final_iff), cFBp]

/-- **FB terminates**: its run is a ranked iteration (the rank of the stratum drops at every switching). -/
theorem fbGraph_mass : D.fbGraph.mass = 1 := by
  rw [fbGraph, Rand.mass_map]; exact D.fbSystem.run_mass D.fb_init D.fb_move D.fb_blo

/-- **FB′ terminates.** -/
theorem fbpGraph_mass : D.fbpGraph.mass = 1 := by
  rw [fbpGraph, Rand.mass_map]; exact D.fbpSystem.run_mass D.fbp_init D.fbp_move D.fbp_blo

theorem cFB_nonneg : 0 ≤ D.cFB :=
  mul_nonneg (D.fbSystem.sigma_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)

theorem cFBp_nonneg : 0 ≤ D.cFBp :=
  mul_nonneg (D.fbpSystem.sigma_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)

/-- **Lemma FB-SUCC′ (a)** (milestone M3). For fixed `K₁ ≥ 1`, `0 < κ ≤ 1` and `C_D`, there are `C_FB` and `m₀` such
that, on `m ≥ m₀` vertices with average degree `D̄ ≥ 1`, `Δ ≤ K₁D̄`, `M₂ ≥ κMD̄` and `D̄ ≤ C_D √m`, FB succeeds with
probability at least `e^{−C_FB D̄}`. -/
theorem fb_succ (K₁ κ C_D : ℝ) (hK : 1 ≤ K₁) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 < C_D) :
    ∃ C_FB : ℝ, ∃ m₀ : ℕ, ∀ D : DegSeq n, m₀ ≤ D.R.card → 1 ≤ D.avgDeg → (D.maxDeg : ℝ) ≤ K₁ * D.avgDeg →
      κ * D.M * D.avgDeg ≤ D.M2 → D.avgDeg ^ 2 ≤ C_D ^ 2 * D.R.card →
        Real.exp (-(C_FB * D.avgDeg)) ≤ D.cFB * D.graphs.card := by
  sorry

/-- **Lemma FB-SUCC′ (b)** (milestone M3). For fixed `K₁ ≥ 1` and `0 < κ ≤ 1` there are `η > 0` and `m₀` such that,
on `m ≥ m₀` vertices with `D̄ ≥ 1`, `Δ ≤ K₁D̄`, `M₂ ≥ κMD̄` and `D̄³ ≤ η m`, FB′ succeeds with probability at least
`1/3`. -/
theorem fbp_succ (K₁ κ : ℝ) (hK : 1 ≤ K₁) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, ∀ D : DegSeq n, m₀ ≤ D.R.card → 1 ≤ D.avgDeg → (D.maxDeg : ℝ) ≤ K₁ * D.avgDeg →
      κ * D.M * D.avgDeg ≤ D.M2 → D.avgDeg ^ 3 ≤ η * D.R.card →
        (1 : ℝ) / 3 ≤ D.cFBp * D.graphs.card := by
  sorry

end DegSeq

end RegularSampling
