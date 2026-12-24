/-
  M5, layer F3: abstract programs. An `ACode` runs on an abstract state type `σ`; its operations are Lean functions,
  each carried together with a structured register program implementing it through an abstraction function
  `abs : List (Col r) → σ` on concrete states satisfying an invariant `Inv`. `ACode.code` is the concrete program,
  `ACode.aden` the abstract denotation (each operation declares its concrete cost as `work κ 0`), and `refine`
  shows that the concrete program has the abstract law (through `abs`) and at most the abstract cost.
-/
import RegularSampling.Machine.RM.CodeSem

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

/-! ### Simulation of iterations through an abstraction function -/

section Sim

variable {τ σ α β : Type} (Dc : τ → τ ⊕ α → ℝ≥0∞) (Da : σ → σ ⊕ β → ℝ≥0∞) (abs : τ → σ) (absO : α → β)
  (Inv : τ → Prop)

theorem tsum_congr_supp {γ : Type} (μ : γ → ℝ≥0∞) (f g : γ → ℝ≥0∞) (h : ∀ z, μ z ≠ 0 → f z = g z) :
    ∑' z, μ z * f z = ∑' z, μ z * g z := by
  refine tsum_congr fun z => ?_
  by_cases hz : μ z = 0
  · simp [hz]
  · rw [h z hz]

theorem tsum_le_supp {γ : Type} (μ : γ → ℝ≥0∞) (f g : γ → ℝ≥0∞) (h : ∀ z, μ z ≠ 0 → f z ≤ g z) :
    ∑' z, μ z * f z ≤ ∑' z, μ z * g z := by
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases hz : μ z = 0
  · simp [hz]
  · exact mul_le_mul_right (h z hz) _

/-- **Iterations simulate through an abstraction function** (laws). -/
theorem iterLim_sim
    (hsim : ∀ x, Inv x → ∀ H : σ ⊕ β → ℝ≥0∞, ∑' z, Dc x z * H (Sum.map abs absO z) = ∑' w, Da (abs x) w * H w)
    (hinv : ∀ x, Inv x → ∀ x', Dc x (.inl x') ≠ 0 → Inv x') :
    ∀ x, Inv x → ∀ G : β → ℝ≥0∞, ∑' y, iterLim Dc x y * G (absO y) = ∑' b, iterLim Da (abs x) b * G b := by
  have key : ∀ N x, Inv x → ∀ G : β → ℝ≥0∞,
      ∑' y, iterDistAux Dc N x y * G (absO y) = ∑' b, iterDistAux Da N (abs x) b * G b := by
    intro N
    induction N with
    | zero => intro x _ G; simp [iterDistAux]
    | succ N ih =>
      intro x hx G
      have e1 : ∀ y, iterDistAux Dc (N + 1) x y * G (absO y) =
          ∑' z, Dc x z * (Sum.elim (fun s' => iterDistAux Dc N s' y) (dl y) z * G (absO y)) := by
        intro y; rw [iterDistAux_succ', ← ENNReal.tsum_mul_right]; simp only [mul_assoc]
      have e2 : ∀ b, iterDistAux Da (N + 1) (abs x) b * G b =
          ∑' w, Da (abs x) w * (Sum.elim (fun s' => iterDistAux Da N s' b) (dl b) w * G b) := by
        intro b; rw [iterDistAux_succ', ← ENNReal.tsum_mul_right]; simp only [mul_assoc]
      have L : ∑' y, iterDistAux Dc (N + 1) x y * G (absO y) =
          ∑' z, Dc x z * ∑' y, Sum.elim (fun s' => iterDistAux Dc N s' y) (dl y) z * G (absO y) := by
        rw [tsum_congr e1, ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left]
      have R : ∑' b, iterDistAux Da (N + 1) (abs x) b * G b =
          ∑' w, Da (abs x) w * ∑' b, Sum.elim (fun s' => iterDistAux Da N s' b) (dl b) w * G b := by
        rw [tsum_congr e2, ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left]
      rw [L, R]
      have h3 : ∀ z, Dc x z ≠ 0 → ∑' y, Sum.elim (fun s' => iterDistAux Dc N s' y) (dl y) z * G (absO y) =
          Sum.elim (fun a => ∑' b, iterDistAux Da N a b * G b) G (Sum.map abs absO z) := by
        intro z hz
        rcases z with x' | y₀
        · simp only [Sum.elim_inl, Sum.map_inl]
          exact ih x' (hinv x hx x' hz) G
        · simp only [Sum.elim_inr, Sum.map_inr]
          exact tsum_dl y₀ (fun y => G (absO y))
      rw [tsum_congr_supp _ _ _ h3, hsim x hx]
      refine tsum_congr fun w => ?_
      congr 1
      rcases w with a | b
      · rfl
      · simp only [Sum.elim_inr]; exact (tsum_dl b G).symm
  intro x hx G
  unfold iterLim
  simp_rw [ENNReal.iSup_mul]
  rw [tsum_iSup_of_monotone, tsum_iSup_of_monotone]
  · exact iSup_congr fun N => key N x hx G
  · intro b N M h; exact mul_le_mul_left (iterDistAux_monotone _ _ _ h) _
  · intro y N M h; exact mul_le_mul_left (iterDistAux_monotone _ _ _ h) _

/-- **Iterations simulate through an abstraction function** (costs). -/
theorem iterCostLim_sim (Kc : τ → ℝ≥0∞) (Ka : σ → ℝ≥0∞) (hK : ∀ x, Inv x → Kc x ≤ Ka (abs x))
    (hsim : ∀ x, Inv x → ∀ H : σ ⊕ β → ℝ≥0∞, ∑' z, Dc x z * H (Sum.map abs absO z) = ∑' w, Da (abs x) w * H w)
    (hinv : ∀ x, Inv x → ∀ x', Dc x (.inl x') ≠ 0 → Inv x') :
    ∀ x, Inv x → iterCostLim Dc Kc x ≤ iterCostLim Da Ka (abs x) := by
  have key : ∀ N x, Inv x → iterCostAux Dc Kc N x ≤ iterCostAux Da Ka N (abs x) := by
    intro N
    induction N with
    | zero => intro x _; simp [iterCostAux]
    | succ N ih =>
      intro x hx
      rw [iterCostAux, iterCostAux]
      gcongr
      · exact hK x hx
      · calc ∑' z, Dc x z * Sum.elim (iterCostAux Dc Kc N) (fun _ => 0) z
            ≤ ∑' z, Dc x z * Sum.elim (iterCostAux Da Ka N) (fun _ => 0) (Sum.map abs absO z) := by
              refine tsum_le_supp _ _ _ fun z hz => ?_
              rcases z with x' | y₀
              · exact ih x' (hinv x hx x' hz)
              · exact le_rfl
          _ = _ := hsim x hx _
  intro x hx
  exact iSup_mono fun N => key N x hx

/-- The results of an iteration whose steps preserve an invariant satisfy it. -/
theorem iterLim_supp (P : τ → Prop) (Q : α → Prop)
    (h : ∀ x, P x → ∀ z, Dc x z ≠ 0 → Sum.elim P Q z) : ∀ x, P x → ∀ y, iterLim Dc x y ≠ 0 → Q y := by
  have key : ∀ N x, P x → ∀ y, iterDistAux Dc N x y ≠ 0 → Q y := by
    intro N
    induction N with
    | zero => intro x _ y hy; simp [iterDistAux] at hy
    | succ N ih =>
      intro x hx y hy
      rw [iterDistAux_succ', ne_eq, ENNReal.tsum_eq_zero] at hy
      push_neg at hy
      obtain ⟨z, hz⟩ := hy
      have hD : Dc x z ≠ 0 := left_ne_zero_of_mul hz
      have hS := right_ne_zero_of_mul hz
      have hz' := h x hx z hD
      rcases z with x' | y'
      · exact ih x' hz' y hS
      · simp only [Sum.elim_inr, dl] at hS hz'
        split_ifs at hS with he
        · rw [← he]; exact hz'
        · exact absurd rfl hS
  intro x hx y hy
  unfold iterLim at hy
  obtain ⟨N, hN⟩ : ∃ N, iterDistAux Dc N x y ≠ 0 := by
    by_contra hc; push_neg at hc; exact hy (by simp [hc])
  exact key N x hx y hN

end Sim

/-! ### Abstract programs -/

section ACode

variable {r : ℕ} {σ : Type} (abs : List (Col r) → σ) (Inv : List (Col r) → Prop)

/-- The law of `p` is the point mass at `y₀` (as seen by test functions). -/
def IsPt {α : Type} (p : Rand α) (y₀ : α) : Prop := ∀ G : α → ℝ≥0∞, ∑' y, p.dist y * G y = G y₀

theorem IsPt.dist_ne {α : Type} {p : Rand α} {y₀ : α} (h : IsPt p y₀) {y : α} (hy : p.dist y ≠ 0) : y = y₀ := by
  classical
  by_contra hne
  have := h fun z => if z = y then 1 else 0
  rw [tsum_eq_single y (fun z hz => by simp [hz]), if_pos rfl, mul_one, if_neg (Ne.symm hne)] at this
  exact hy this

/-- A deterministic operation `f`, implemented with cost at most `κ`: through `abs`, the law of the code is the
point mass at `f`, its support satisfies the invariant. -/
structure OpImpl (f : σ → σ) (κ : σ → ℕ) where
  code : Code r
  spec : ∀ cs, Inv cs → (∀ G : σ → ℝ≥0∞, ∑' y, (code.den cs).dist y * G (abs y) = G (f (abs cs))) ∧
    (∀ y, (code.den cs).dist y ≠ 0 → Inv y) ∧ (code.den cs).cost 1 ≤ κ (abs cs)

/-- A coin operation `f b`, implemented with cost at most `κ`. -/
structure RndImpl (f : Bool → σ → σ) (κ : σ → ℕ) where
  code : Code r
  spec : ∀ cs, Inv cs → (∀ G : σ → ℝ≥0∞, ∑' y, (code.den cs).dist y * G (abs y) =
      2⁻¹ * G (f false (abs cs)) + 2⁻¹ * G (f true (abs cs))) ∧
    (∀ y, (code.den cs).dist y ≠ 0 → Inv y) ∧ (code.den cs).cost 1 ≤ κ (abs cs)

/-- A test `tst`, implemented by a fragment `pre` that keeps the abstract state and prepares the columns, then a test
step `t` (the identity on the prepared columns) with acceptance `acc`; the whole costs at most `κ`. -/
structure TestImpl (tst : σ → Bool) (κ : σ → ℕ) where
  pre : Code r
  t : ColOp r
  acc : OpSt r → Bool
  spec : ∀ cs, Inv cs → (∀ G : σ → ℝ≥0∞, ∑' y, (pre.den cs).dist y * G (abs y) = G (abs cs)) ∧
    (∀ y, (pre.den cs).dist y ≠ 0 → Inv y ∧ abs y = abs cs ∧ acc (t.final y) = tst (abs cs) ∧ t.apply y = y) ∧
    (pre.den cs).cost 1 + ∑' y, (pre.den cs).dist y * (y.length + 1 : ℝ≥0∞) ≤ κ (abs cs)

/-- Abstract programs, carrying their implementations. -/
inductive ACode : Type 1 where
  | op (f : σ → σ) (κ : σ → ℕ) (impl : OpImpl abs Inv f κ)
  | rnd (f : Bool → σ → σ) (κ : σ → ℕ) (impl : RndImpl abs Inv f κ)
  | seq (c₁ c₂ : ACode)
  | ite (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) (c₁ c₂ : ACode)
  | loop (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) (c : ACode)

namespace ACode

variable {abs Inv}

/-- The concrete program. -/
def code : ACode abs Inv → Code r
  | op _ _ impl => impl.code
  | rnd _ _ impl => impl.code
  | seq c₁ c₂ => .seq c₁.code c₂.code
  | ite _ _ impl c₁ c₂ => .seq impl.pre (.ite impl.t impl.acc c₁.code c₂.code)
  | loop _ _ impl c => .loop impl.pre impl.t impl.acc c.code

/-- The abstract denotation. -/
noncomputable def aden : ACode abs Inv → σ → Rand σ
  | op f κ _, a => .bind (.work (κ a) 0) fun _ => .pure (f a)
  | rnd f κ _, a => .bind (.work (κ a) 0) fun _ => .bind .coin fun b => .pure (f b a)
  | seq c₁ c₂, a => .bind (c₁.aden a) c₂.aden
  | ite tst κ _ c₁ c₂, a => .bind (.work (κ a) 0) fun _ => if tst a then c₁.aden a else c₂.aden a
  | loop tst κ _ c, a => .iter a fun a => .bind (.work (κ a) 0) fun _ =>
    if tst a then Rand.map .inl (c.aden a) else .pure (.inr a)

theorem cost_work_zero (c : ℕ) (e : ℕ) : (Rand.work c 0).cost e = (c : ℝ≥0∞) := by
  rw [cost_work]; simp

theorem cost_bind_work0 {β : Type} (c : ℕ) (k : Unit → Rand β) :
    (Rand.bind (Rand.work c 0) k).cost 0 = (c : ℝ≥0∞) + (k ()).cost 0 := by
  rw [cost_bind, cost_work_zero, tsum_unit, dist_work, one_mul]

theorem dist_bind_ne {α β : Type} {p : Rand α} {k : α → Rand β} {y : β} (h : (Rand.bind p k).dist y ≠ 0) :
    ∃ x, p.dist x ≠ 0 ∧ (k x).dist y ≠ 0 := by
  rw [dist_bind, ne_eq, ENNReal.tsum_eq_zero] at h
  push_neg at h
  obtain ⟨x, hx⟩ := h
  exact ⟨x, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩

theorem IsPt.tsum {α : Type} {p : Rand α} {y₀ : α} (h : IsPt p y₀) (G : α → ℝ≥0∞) :
    ∑' y, p.dist y * G y = G y₀ := h G

theorem tsum_const_of_law {α : Type} (p : Rand α) (abs' : α → σ) (a : σ)
    (h : ∀ G : σ → ℝ≥0∞, ∑' y, p.dist y * G (abs' y) = G a) (K : ℝ≥0∞) : ∑' y, p.dist y * K = K :=
  h fun _ => K

/-- **Refinement**: the concrete program has the abstract law (through `abs`), keeps the invariant on its support,
and costs at most the abstract cost. -/
theorem refine : ∀ (A : ACode abs Inv) (cs : List (Col r)), Inv cs →
    (∀ G : σ → ℝ≥0∞, ∑' y, (A.code.den cs).dist y * G (abs y) = ∑' a, (A.aden (abs cs)).dist a * G a) ∧
    (∀ y, (A.code.den cs).dist y ≠ 0 → Inv y) ∧
    (A.code.den cs).cost 1 ≤ (A.aden (abs cs)).cost 0
  | op f κ impl, cs, hcs => by
    obtain ⟨hl, hs, hc⟩ := impl.spec cs hcs
    refine ⟨fun G => ?_, hs, ?_⟩
    · rw [code, hl, aden, tsum_work, tsum_rpure]
    · rw [code, aden, cost_bind_work0, cost_pure, add_zero]; exact hc
  | rnd f κ impl, cs, hcs => by
    obtain ⟨hl, hs, hc⟩ := impl.spec cs hcs
    refine ⟨fun G => ?_, hs, ?_⟩
    · rw [code, hl, aden, tsum_work, tsum_coin, tsum_rpure, tsum_rpure]
    · rw [code, aden, cost_bind_work0, cost_bind, cost_coin]
      simp only [cost_pure, mul_zero, tsum_zero, add_zero]
      exact hc.trans (le_self_add)
  | seq c₁ c₂, cs, hcs => by
    obtain ⟨hl₁, hs₁, hc₁⟩ := refine c₁ cs hcs
    refine ⟨fun G => ?_, fun y hy => ?_, ?_⟩
    · rw [code, Code.den, tsum_bind, aden, tsum_bind]
      rw [tsum_congr_supp _ _ (fun x => ∑' a, (c₂.aden (abs x)).dist a * G a)
        (fun x hx => (refine c₂ x (hs₁ x hx)).1 G)]
      exact hl₁ fun a => ∑' a', (c₂.aden a).dist a' * G a'
    · rw [code, Code.den] at hy
      obtain ⟨x, hx, hxy⟩ := dist_bind_ne hy
      exact (refine c₂ x (hs₁ x hx)).2.1 y hxy
    · rw [code, Code.den, cost_bind, aden, cost_bind]
      gcongr
      calc ∑' x, (c₁.code.den cs).dist x * (c₂.code.den x).cost 1
          ≤ ∑' x, (c₁.code.den cs).dist x * (c₂.aden (abs x)).cost 0 :=
            tsum_le_supp _ _ _ fun x hx => (refine c₂ x (hs₁ x hx)).2.2
        _ = _ := hl₁ fun a => (c₂.aden a).cost 0
  | ite tst κ impl c₁ c₂, cs, hcs => by
    obtain ⟨hl, hs, hc⟩ := impl.spec cs hcs
    have hit : ∀ x, (impl.pre.den cs).dist x ≠ 0 → ∀ G : List (Col r) → ℝ≥0∞,
        ∑' y, ((Code.ite impl.t impl.acc c₁.code c₂.code).den x).dist y * G y =
          if tst (abs cs) then ∑' y, (c₁.code.den x).dist y * G y else ∑' y, (c₂.code.den x).dist y * G y := by
      intro x hx G
      obtain ⟨-, -, hacc, happ⟩ := hs x hx
      rw [Code.tsum_den_ite, hacc, happ]
    refine ⟨fun G => ?_, fun y hy => ?_, ?_⟩
    · rw [code, Code.den, tsum_bind, aden, tsum_work]
      rw [tsum_congr_supp _ _ (fun _ => ∑' a, ((if tst (abs cs) then c₁.aden (abs cs) else c₂.aden (abs cs))).dist a
          * G a) (fun x hx => ?_)]
      · exact tsum_const_of_law _ abs _ hl _
      · obtain ⟨hix, hax, -, -⟩ := hs x hx
        rw [hit x hx]
        split_ifs
        · rw [(refine c₁ x hix).1 G, hax]
        · rw [(refine c₂ x hix).1 G, hax]
    · rw [code, Code.den] at hy
      obtain ⟨x, hx, hxy⟩ := dist_bind_ne hy
      obtain ⟨hix, -, hacc, happ⟩ := hs x hx
      rw [Code.den] at hxy
      obtain ⟨u, -, hxy⟩ := dist_bind_ne hxy
      rw [hacc, happ] at hxy
      split_ifs at hxy
      · exact (refine c₁ x hix).2.1 y hxy
      · exact (refine c₂ x hix).2.1 y hxy
    · rw [code, Code.den, cost_bind, aden, cost_bind_work0]
      calc (impl.pre.den cs).cost 1 + ∑' x, (impl.pre.den cs).dist x *
            ((Code.ite impl.t impl.acc c₁.code c₂.code).den x).cost 1
          ≤ (impl.pre.den cs).cost 1 + ∑' x, (impl.pre.den cs).dist x * ((x.length + 1 : ℝ≥0∞) +
              (if tst (abs cs) then c₁.aden (abs cs) else c₂.aden (abs cs)).cost 0) := by
            refine add_le_add le_rfl (tsum_le_supp _ _ _ fun x hx => ?_)
            obtain ⟨hix, hax, hacc, happ⟩ := hs x hx
            rw [Code.cost_den_ite, hacc, happ]
            gcongr
            split_ifs
            · rw [← hax]; exact (refine c₁ x hix).2.2
            · rw [← hax]; exact (refine c₂ x hix).2.2
        _ = (impl.pre.den cs).cost 1 + ∑' x, (impl.pre.den cs).dist x * (x.length + 1 : ℝ≥0∞) +
              (if tst (abs cs) then c₁.aden (abs cs) else c₂.aden (abs cs)).cost 0 := by
            simp_rw [mul_add]
            rw [ENNReal.tsum_add, tsum_const_of_law _ abs _ hl, add_assoc]
        _ ≤ _ := by
            gcongr
  | loop tst κ impl c, cs, hcs => by
    -- the one-iteration law and cost of the concrete loop
    have hbody : ∀ x, Inv x → (∀ H : List (Col r) ⊕ List (Col r) → ℝ≥0∞,
          ∑' z, (Code.loopBody impl.pre impl.t impl.acc c.code x).dist z * H z =
            ∑' x', (impl.pre.den x).dist x' *
              (if tst (abs x) then ∑' y, (c.code.den x').dist y * H (.inl y) else H (.inr x'))) ∧
        (Code.loopBody impl.pre impl.t impl.acc c.code x).cost 1 ≤ (impl.pre.den x).cost 1 +
          ∑' x', (impl.pre.den x).dist x' * ((x'.length + 1 : ℝ≥0∞) +
            (if tst (abs x) then (c.code.den x').cost 1 else 0)) := by
      intro x hx
      obtain ⟨-, hs, -⟩ := impl.spec x hx
      refine ⟨fun H => ?_, ?_⟩
      · rw [Code.loopBody, tsum_bind]
        refine tsum_congr_supp _ _ _ fun x' hx' => ?_
        obtain ⟨-, -, hacc, happ⟩ := hs x' hx'
        rw [tsum_work, hacc, happ]
        split_ifs
        · rw [tsum_rmap]
        · rw [tsum_rpure]
      · rw [Code.loopBody, cost_bind]
        refine add_le_add le_rfl (le_of_eq (tsum_congr_supp _ _ _ fun x' hx' => ?_))
        obtain ⟨-, -, hacc, happ⟩ := hs x' hx'
        rw [cost_bind_work, hacc, happ]
        split_ifs
        · rw [cost_map]
        · rw [cost_pure]
    -- the abstract one-iteration body
    set abody : σ → Rand (σ ⊕ σ) := fun a => .bind (.work (κ a) 0) fun _ =>
      if tst a then Rand.map .inl (c.aden a) else .pure (.inr a) with habody
    have ha_law : ∀ a (H : σ ⊕ σ → ℝ≥0∞), ∑' w, (abody a).dist w * H w =
        if tst a then ∑' a', (c.aden a).dist a' * H (.inl a') else H (.inr a) := by
      intro a H
      rw [habody, tsum_work]
      split_ifs
      · rw [tsum_rmap]
      · rw [tsum_rpure]
    have ha_cost : ∀ a, (abody a).cost 0 = κ a + if tst a then (c.aden a).cost 0 else 0 := by
      intro a
      rw [habody, cost_bind_work0]
      split_ifs
      · rw [cost_map]
      · rw [cost_pure]
    have hsim : ∀ x, Inv x → ∀ H : σ ⊕ σ → ℝ≥0∞,
        ∑' z, (Code.loopBody impl.pre impl.t impl.acc c.code x).dist z * H (Sum.map abs abs z) =
          ∑' w, (abody (abs x)).dist w * H w := by
      intro x hx H
      obtain ⟨hl, hs, -⟩ := impl.spec x hx
      rw [(hbody x hx).1 (fun z => H (Sum.map abs abs z)), ha_law]
      rw [tsum_congr_supp _ _ (fun _ => if tst (abs x) then ∑' a', (c.aden (abs x)).dist a' * H (.inl a')
          else H (.inr (abs x))) (fun x' hx' => ?_)]
      · exact tsum_const_of_law _ abs _ hl _
      · obtain ⟨hix, hax, -, -⟩ := hs x' hx'
        split_ifs
        · rw [← hax]; exact (refine c x' hix).1 fun a => H (.inl a)
        · simp only [Sum.map_inr, hax]
    have hsupp : ∀ x, Inv x → ∀ z, (Code.loopBody impl.pre impl.t impl.acc c.code x).dist z ≠ 0 →
        Sum.elim Inv Inv z := by
      intro x hx z hz
      obtain ⟨-, hs, -⟩ := impl.spec x hx
      rw [Code.loopBody] at hz
      obtain ⟨x', hx', hz⟩ := dist_bind_ne hz
      obtain ⟨hix, -, hacc, happ⟩ := hs x' hx'
      obtain ⟨u, -, hz⟩ := dist_bind_ne hz
      rw [hacc, happ] at hz
      split_ifs at hz
      · rw [Rand.map] at hz
        obtain ⟨y, hy, hz⟩ := dist_bind_ne hz
        have : Sum.inl y = z := by
          by_contra hne; exact hz (dist_pure_ne hne)
        rw [← this]; exact (refine c x' hix).2.1 y hy
      · have : Sum.inr x' = z := by
          by_contra hne; exact hz (dist_pure_ne hne)
        rw [← this]; exact hix
    have hinv : ∀ x, Inv x → ∀ x', (Code.loopBody impl.pre impl.t impl.acc c.code x).dist (.inl x') ≠ 0 → Inv x' :=
      fun x hx x' h => hsupp x hx (.inl x') h
    refine ⟨fun G => ?_, fun y hy => ?_, ?_⟩
    · exact iterLim_sim (fun s z => (Code.loopBody impl.pre impl.t impl.acc c.code s).dist z)
        (fun a w => (abody a).dist w) abs abs Inv hsim hinv cs hcs G
    · exact iterLim_supp (fun s z => (Code.loopBody impl.pre impl.t impl.acc c.code s).dist z) Inv Inv hsupp cs hcs
        y hy
    · refine iterCostLim_sim (fun s z => (Code.loopBody impl.pre impl.t impl.acc c.code s).dist z)
        (fun a w => (abody a).dist w) abs abs Inv
        (fun s => (Code.loopBody impl.pre impl.t impl.acc c.code s).cost 1) (fun a => (abody a).cost 0)
        (fun x hx => ?_) hsim hinv cs hcs
      obtain ⟨hl, hs, hc⟩ := impl.spec x hx
      refine (hbody x hx).2.trans ?_
      rw [ha_cost]
      calc (impl.pre.den x).cost 1 + ∑' x', (impl.pre.den x).dist x' * ((x'.length + 1 : ℝ≥0∞) +
            (if tst (abs x) then (c.code.den x').cost 1 else 0))
          ≤ (impl.pre.den x).cost 1 + ∑' x', (impl.pre.den x).dist x' * ((x'.length + 1 : ℝ≥0∞) +
              (if tst (abs x) then (c.aden (abs x)).cost 0 else 0)) := by
            refine add_le_add le_rfl (tsum_le_supp _ _ _ fun x' hx' => ?_)
            obtain ⟨hix, hax, -, -⟩ := hs x' hx'
            gcongr
            split_ifs
            · rw [← hax]; exact (refine c x' hix).2.2
            · exact le_rfl
        _ = (impl.pre.den x).cost 1 + ∑' x', (impl.pre.den x).dist x' * (x'.length + 1 : ℝ≥0∞) +
              (if tst (abs x) then (c.aden (abs x)).cost 0 else 0) := by
            simp_rw [mul_add]
            rw [ENNReal.tsum_add, tsum_const_of_law _ abs _ hl, add_assoc]
        _ ≤ _ := by gcongr

/-- **Collapse**: a deterministic abstract program is an operation of the same level. -/
def toOpImpl (A : ACode abs Inv) (F : σ → σ) (κ : σ → ℕ) (hF : ∀ a, IsPt (A.aden a) (F a))
    (hκ : ∀ a, (A.aden a).cost 0 ≤ κ a) : OpImpl abs Inv F κ :=
  ⟨A.code, fun cs hcs => by
    obtain ⟨hl, hs, hc⟩ := refine A cs hcs
    exact ⟨fun G => by rw [hl, hF], hs, hc.trans (hκ _)⟩⟩

end ACode

end ACode

end RM

end RegularSampling
