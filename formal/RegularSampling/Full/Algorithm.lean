/-
  Algorithm SAR-FULL (full_proof.md Part V): its parameters, node classification, upper bounds `U`, envelope,
  proposal, coins and node programs, and the per-node exactness conditions (E1)–(E4).

  The definitions are mathematical: `U` and the coin biases are real numbers (counts, `F_p`, `β*`), and coins with
  real bias are flipped by lazy comparison (`Rand.realCoin`). The implementation theorem (milestone M5) realizes the
  output distribution with certified numerics.
-/
import RegularSampling.Graph.SwitchSamplers
import RegularSampling.Sampler.Step
import RegularSampling.Analysis.IM

namespace RegularSampling

open scoped ENNReal

/-- The numerical parameters of SAR-FULL (V.1). `p = 3` and `σ = 1/8` are fixed.
* `ε`, `K`: the bands (inner band `ε ≤ r ≤ K`, `r̄ ≥ ε`; severe: `r < ε/2`, `r > 2K` or `r̄ < ε/2`);
* `ηZ`, `δZ`: the Z2 thresholds;
* `B`: hand-off below `D < 6 B m^{1/8}`;
* `m₁`: BASE at `m ≤ max(m₁, 3 log₂ n)`;
* `cp`: the error constant of [IM] Thm 1.2 at `p = 3`, used in `K_m`;
* `Γ`: the hand-off excess (3);
* `Bstar`, `Cenv`: the envelope, `B*` or `B* · 3^{⌈Cenv · D⌉}` at nodes that may have an FB-fallback child;
* `Cstar`: the fallback split (BASE-fallback iff `D ≥ C_* √m`). -/
structure FullParams where
  ε : ℚ
  K : ℚ
  ηZ : ℚ
  δZ : ℚ
  B : ℚ
  m₁ : ℕ
  cp : ℚ
  Γ : ℚ
  Bstar : ℚ
  Cenv : ℚ
  Cstar : ℚ

/-- The node types of V.2. -/
inductive NodeType
  | base | baseFallback | fbFallback | handoff | outOfBand | tame
  deriving DecidableEq

/-- Formula nodes (types 4 and 5) take SAR-BF steps; all other nodes are terminal. -/
def NodeType.isFormula : NodeType → Bool
  | .outOfBand | .tame => true
  | _ => false

namespace FullParams

variable (Θ : FullParams) {n : ℕ} (d : ℕ) (v : RegNode n)

/-! ### Quantities at a node -/

/-- `ℓ₀` of F_p for `p = 3`, `σ = 1/8` ([IM]: `ℓ₀ = 64`, `r₀ = ℓ₀ − 2 = 62`). -/
noncomputable def ell0 : ℕ := IM.ell0 3 (1 / 8)

/-- The root density `λ = d / (n − 1)`. -/
def lam (n d : ℕ) : ℚ := (d : ℚ) / ((n - 1 : ℕ) : ℚ)

/-- The BASE cutoff `m₀ = max(m₁, 3(⌊log₂ n⌋ + 1))`. -/
def m0 (n : ℕ) : ℕ := max Θ.m₁ (3 * (Nat.log 2 n + 1))

/-- `D = λ(m − 1)` and `D̄ = (1 − λ)(m − 1)`. -/
def Dm : ℚ := lam n d * ((v.m - 1 : ℕ) : ℚ)
def Dbar : ℚ := (1 - lam n d) * ((v.m - 1 : ℕ) : ℚ)

/-- Degree ratio `r_j = y_j / D` and co-degree ratio `r̄_j = (m − 1 − y_j) / D̄`. -/
def ratio (j : Fin n) : ℚ := (v.resDeg d j : ℚ) / Dm d v
def coratio (j : Fin n) : ℚ := (((v.m - 1 : ℕ) : ℚ) - v.resDeg d j) / Dbar d v

def severe (j : Fin n) : Bool :=
  decide (ratio d v j < Θ.ε / 2) || decide (2 * Θ.K < ratio d v j) || decide (coratio d v j < Θ.ε / 2)

def inBand (j : Fin n) : Bool :=
  decide (Θ.ε ≤ ratio d v j) && decide (ratio d v j ≤ Θ.K) && decide (Θ.ε ≤ coratio d v j)

/-- The residual vertices whose degree deviates from `D` by more than `η D − a`. -/
def deviants (η a : ℚ) : Finset (Fin n) :=
  v.residual.filter fun j => η * Dm d v - a < |(v.resDeg d j : ℚ) - Dm d v|

/-- (Z2): at least `δZ · m` residual vertices deviate by more than `ηZ · D`. -/
def z2 : Bool := decide (Θ.δZ * v.m ≤ ((deviants d v Θ.ηZ 0).card : ℚ))

/-- **Node classification (V.2)**; the first rule that applies wins. The second hand-off clause is the reduction
`d ≤ n^{1/4}`: FB′ at the root. -/
def nodeType : NodeType :=
  if v.m ≤ Θ.m0 n then .base
  else if (∃ j ∈ v.residual, Θ.severe d v j = true) ∨ Θ.z2 d v = true then
    (if Θ.Cstar ^ 2 * v.m ≤ Dm d v ^ 2 then .baseFallback else .fbFallback)
  else if Dm d v ^ 8 < (6 * Θ.B) ^ 8 * v.m ∨ (v.E = ∅ ∧ d ^ 4 ≤ n) then .handoff
  else if ∃ j ∈ v.residual, Θ.inBand d v j = false then .outOfBand
  else .tame

/-- The score `σ_j = max(ε/r_j, r_j/K, ε/r̄_j)` of OUT-OF-BAND exposure. -/
def score (j : Fin n) : ℚ := max (max (Θ.ε / ratio d v j) (ratio d v j / Θ.K)) (Θ.ε / coratio d v j)

/-- **Exposure rule.** OUT-OF-BAND nodes expose a residual vertex of largest score (ties: least index); all other
nodes the least residual vertex (`none`). -/
def rule (v : RegNode n) : Option (Fin n) :=
  if Θ.nodeType d v = .outOfBand then
    let best := v.residual.filter fun j => ∀ k ∈ v.residual, Θ.score d v k ≤ Θ.score d v j
    if h : best.Nonempty then some (best.min' h) else none
  else none

/-- The exposure tree of SAR-FULL. -/
noncomputable def tree (n d : ℕ) : ExpTree (RegNode n) (Fin n → Fin n → Bool) := regTree n d (Θ.rule d)

/-- The residual degree sequence. -/
def resDS : DegSeq n := ⟨v.residual, v.resDeg d⟩

/-- The residual degree sequence on `Fin m`. -/
def resSeq : Fin v.m → ℕ := fun i => v.resDeg d (v.residual.orderEmbOfFin rfl i)

/-- `β*` of the residual sequence, as a function on `Fin n` (0 off the residual set). -/
noncomputable def betaAt (j : Fin n) : ℝ :=
  if h : j ∈ v.residual then IM.betaStar (resSeq d v) ((v.residual.orderIsoOfFin rfl).symm ⟨j, h⟩) else 0

/-- `F_p` of the residual sequence on `K_m` at `β*` (real when `δ = 0`). -/
noncomputable def Fp : ℝ :=
  (IM.formulaF (IM.completeHost v.m) (resSeq d v) (IM.betaStar (resSeq d v)) ell0 (ell0 - 2)).re

/-- `K_m = Π_{k = m₁+1}^{m} (1 + k⁻²)(1 + c_p k⁻³)/(1 − c_p (k − 1)⁻³)` (V.1 (8)). -/
def Kfac (m : ℕ) : ℚ :=
  ∏ k ∈ Finset.Ioc Θ.m₁ m, (1 + 1 / (k : ℚ) ^ 2) * (1 + Θ.cp / (k : ℚ) ^ 3) / (1 - Θ.cp / ((k - 1 : ℕ) : ℚ) ^ 3)

/-- **The upper bounds `U` (V.2)**: `N` at BASE and FALLBACK nodes, `1/c` (FB′'s per-graph probability) at HAND-OFF
nodes, and `Γ F_p K_m` at formula nodes (clamped at 0; it is positive wherever [IM] applies). -/
noncomputable def Ureal : ℝ :=
  match Θ.nodeType d v with
  | .base | .baseFallback | .fbFallback => ((v.completions d).card : ℝ)
  | .handoff => if (resDS d v).cFBp = 0 then 0 else 1 / ((resDS d v).cFBp : ℝ)
  | .outOfBand | .tame => max 0 ((Θ.Γ : ℝ) * Fp d v * (Θ.Kfac v.m : ℝ))

/-! ### Envelope, proposal and coins at a formula node -/

/-- Near-severe (IV.5): within `c_K / D` of severe, with `c_K = 2 + 4K`. -/
def nearSevere (j : Fin n) : Bool :=
  let cK := 2 + 4 * Θ.K
  decide (ratio d v j < Θ.ε / 2 + cK / Dm d v) || decide (2 * Θ.K - cK / Dm d v < ratio d v j) ||
    decide (coratio d v j < Θ.ε / 2 + cK / Dm d v)

/-- Near-Z2 (IV.6 (Z)): at least `δZ (m − 1)` vertices deviate by more than `ηZ D − 2`. -/
def nearZ2 : Bool := decide (Θ.δZ * ((v.m - 1 : ℕ) : ℚ) ≤ ((deviants d v Θ.ηZ 2).card : ℚ))

/-- The computable superset condition "may have an FB-fallback child" when exposing `u` (V.2). -/
def mayFB (u : Fin n) : Bool :=
  decide ((lam n d * ((v.m - 2 : ℕ) : ℚ)) ^ 2 < Θ.Cstar ^ 2 * ((v.m - 1 : ℕ) : ℚ)) &&
    (decide (∃ j ∈ v.residual.erase u, Θ.nearSevere d v j = true) || Θ.nearZ2 d v)

/-- The envelope `B̃`. -/
def Btilde (u : Fin n) : ℚ := if Θ.mayFB d v u then Θ.Bstar * 3 ^ ⌈Θ.Cenv * Dm d v⌉₊ else Θ.Bstar

/-- The factory slack `δ = m⁻² / 2`. -/
def slack : ℚ := 1 / (2 * (v.m : ℚ) ^ 2)

/-- Declared work of formula computations at `v` (Newton's method for `β*`, `F_p` by Wick sums up to `r₀`). -/
def formulaWork : ℕ := (v.m + 1) ^ 140

/-- Declared work of exact counting at `v` (Lemma BASE, `8^m · poly(m)`). -/
def baseWork : ℕ := 8 ^ v.m * (v.m + 1) ^ 4

/-- Proposal weights `e^{β*_j}`. -/
noncomputable def weight (j : Fin n) : ℝ := Real.exp (betaAt d v j)

/-- The proposal `q = 0.95 q_β + 0.05 · uniform` on the neighbourhoods of `u` (V.2). `q_β` is the
conditional-Bernoulli law with weights `e^{β*_j}` on the possible neighbours. -/
noncomputable def proposal (u : Fin n) : Rand (Finset (Fin n)) :=
  .bind (Rand.bernoulli (19 / 20)) fun b =>
    if b then Rand.condBernoulli ((v.cands d u).sort (· ≤ ·)) (weight d v) (v.resDeg d u) (formulaWork v)
    else Rand.uniform (v.nbhds d u)

open Classical in
/-- The point masses of the proposal (zero off the candidate neighbourhoods). -/
noncomputable def qp (u : Fin n) (S : Finset (Fin n)) : ℝ :=
  if S ∈ v.nbhds d u then
    19 / 20 * ((∏ j ∈ S, weight d v j) /
        (((v.cands d u).sort (· ≤ ·)).map (weight d v) : Multiset ℝ).esymm (v.resDeg d u)) +
      1 / 20 / ((v.nbhds d u).card : ℝ)
  else 0

/-- Declared size of the computation behind a child's coin: BASE counts at BASE-type children, formulas otherwise. -/
def coinSize (c : RegNode n) : ℕ :=
  match Θ.nodeType d c with
  | .base | .baseFallback => baseWork c
  | _ => formulaWork c

/-- **Base coins of SAR-BF (V.2).** For the child `c` of neighbourhood `S`, a coin of probability
`w(S)/B̃ = U(c) / (q(S) U(v) B̃)`. At FB-fallback children (Lemma LEAF-COIN (b)) it is one FB run AND a coin of
probability `1 / (c_FB q(S) U(v) B̃)`, so `N(c)` is never computed. -/
noncomputable def coinFor (u : Fin n) (S : Finset (Fin n)) : Rand Bool :=
  let c := v.expose u S
  if Θ.nodeType d c = .fbFallback then
    .bind (resDS d c).fbGraph fun o =>
      if o.isSome then
        Rand.realCoin (1 / ((resDS d c).cFB * qp d v u S * Θ.Ureal d v * Θ.Btilde d v u)) (formulaWork v)
      else .pure false
  else Rand.realCoin (Θ.Ureal d c / (qp d v u S * Θ.Ureal d v * Θ.Btilde d v u)) (Θ.coinSize d c)

/-! ### Node programs and the sampler -/

/-- One SAR-BF step at a formula node (Lemma SAR-BF): proposal, base coins, Huber's factory with constant `B̃` and
slack `m⁻²/2`, then the acceptance stage. -/
noncomputable def stepProg : Rand (Option (RegNode n)) :=
  if h : v.residual.Nonempty then
    let u := RegNode.exposed (Θ.rule d) v h
    .bind (.work (formulaWork v) (formulaWork v)) fun _ =>
      Rand.map (Option.map (v.expose u)) (sarbfStep (proposal d v u) (Θ.coinFor d v u) (Θ.Btilde d v u) (slack v))
  else .pure none

/-- Terminal samplers: BASE (exact counting, `U = N`), FB-fallback (FB until success, `U = N`, Lemma LEAF-COIN (a)),
HAND-OFF (one FB′ run, `U = 1/c`, Lemma HANDOFF). -/
noncomputable def termProg : Rand (Option (Fin n → Fin n → Bool)) :=
  match Θ.nodeType d v with
  | .base | .baseFallback =>
    .bind (.work (baseWork v) (baseWork v)) fun _ => Rand.map some (Rand.uniform (v.completions d))
  | .fbFallback => Rand.loop (Rand.map (fun o => o.map v.fill |>.map some) (resDS d v).fbGraph)
  | .handoff => Rand.map (Option.map v.fill) (resDS d v).fbpGraph
  | .outOfBand | .tame => .pure none

/-- SAR-FULL's node programs. -/
noncomputable def programs (n d : ℕ) : NodePrograms (RegNode n) (Fin n → Fin n → Bool) where
  isTerminal v := !(Θ.nodeType d v).isFormula
  term v := Θ.termProg d v
  step v := Θ.stepProg d v

/-- SAR-FULL's upper bounds, as extended reals. -/
noncomputable def U (n d : ℕ) (v : RegNode n) : ℝ≥0∞ := ENNReal.ofReal (Θ.Ureal d v)

/-- **The sampler.** For `d > (n − 1)/2` it samples the complement. -/
noncomputable def sampler (n d : ℕ) : Rand (Fin n → Fin n → Bool) :=
  if n ≤ 2 * d then Rand.map complAdj (RegularSampling.sampler (Θ.programs n (n - 1 - d)) (RegNode.root n))
  else RegularSampling.sampler (Θ.programs n d) (RegNode.root n)

/-! ### The exactness conditions -/

/-- **The per-node exactness conditions (V.3, V.5′).**
* FB-fallback and HAND-OFF nodes with a completion: the switching sampler has positive per-graph probability.
* Formula nodes: `U > 0` exactly when there is a completion (formula nodes are tame, hence graphical), and where
  `U > 0`:
  - `2 ≤ B̃` (the factory needs `C ≥ 2`);
  - (E1) superadditivity with slack: `Σ_S U(c_S) ≤ (1 − m⁻²/2) U(v)`;
  - (E2) and (E3) the envelope: `U(c_S) ≤ q(S) U(v) B̃` at every child that is not FB-fallback;
  - (E4) at FB-fallback children with a completion: `c_FB > 0` and `1 ≤ c_FB q(S) U(v) B̃`. -/
noncomputable def ExactConds (n d : ℕ) (v : RegNode n) : Prop :=
  match Θ.nodeType d v with
  | .base | .baseFallback => True
  | .fbFallback => 0 < (v.completions d).card → 0 < (resDS d v).cFB
  | .handoff => 0 < (v.completions d).card → 0 < (resDS d v).cFBp
  | .outOfBand | .tame =>
    (0 < (v.completions d).card ↔ 0 < Θ.Ureal d v) ∧
    (0 < Θ.Ureal d v → ∀ h : v.residual.Nonempty,
      let u := RegNode.exposed (Θ.rule d) v h
      2 ≤ Θ.Btilde d v u ∧
      ∑ S ∈ v.nbhds d u, Θ.Ureal d (v.expose u S) ≤ (1 - (slack v : ℝ)) * Θ.Ureal d v ∧
      (∀ S ∈ v.nbhds d u, Θ.nodeType d (v.expose u S) ≠ .fbFallback →
        Θ.Ureal d (v.expose u S) ≤ qp d v u S * Θ.Ureal d v * Θ.Btilde d v u) ∧
      (∀ S ∈ v.nbhds d u, Θ.nodeType d (v.expose u S) = .fbFallback →
        0 < ((v.expose u S).completions d).card →
          0 < (resDS d (v.expose u S)).cFB ∧
          1 ≤ ((resDS d (v.expose u S)).cFB : ℝ) * qp d v u S * Θ.Ureal d v * Θ.Btilde d v u))

end FullParams

end RegularSampling
