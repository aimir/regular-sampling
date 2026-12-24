/-
  M5, layer F3: while loops in deterministic abstract programs. `loopFin` is the state at exit, `loopCost` the
  potential of the loop's cost (both by well-founded recursion on a rank); `DetA.while'` packages `DetA.loop`;
  `loopFin_inv` is the invariant rule. Also: negated tests and an identity operation at any level.
-/
import RegularSampling.Machine.RM.DetA

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

variable {σ : Type}

section Fin

variable (tst : σ → Bool) (F : σ → σ) (rank : σ → ℕ) (hrank : ∀ a, tst a = true → rank (F a) < rank a)

/-- The state at loop exit. -/
def loopFin (tst : σ → Bool) (F : σ → σ) (rank : σ → ℕ) (hrank : ∀ a, tst a = true → rank (F a) < rank a)
    (a : σ) : σ := if h : tst a = true then loopFin tst F rank hrank (F a) else a
termination_by rank a
decreasing_by exact hrank a h

theorem loopFin_eq (a : σ) : loopFin tst F rank hrank a = if tst a then loopFin tst F rank hrank (F a) else a := by
  rw [loopFin]; by_cases h : tst a = true <;> simp [h]

/-- The cost potential of a loop: test cost `κ`, body cost `K`. -/
noncomputable def loopCost (tst : σ → Bool) (F : σ → σ) (rank : σ → ℕ)
    (hrank : ∀ a, tst a = true → rank (F a) < rank a) (κ : σ → ℝ≥0∞) (K : σ → ℝ≥0∞) (a : σ) : ℝ≥0∞ :=
  κ a + if h : tst a = true then K a + loopCost tst F rank hrank κ K (F a) else 0
termination_by rank a
decreasing_by exact hrank a h

theorem loopCost_eq (κ K : σ → ℝ≥0∞) (a : σ) :
    loopCost tst F rank hrank κ K a = κ a + if tst a then K a + loopCost tst F rank hrank κ K (F a) else 0 := by
  rw [loopCost]; by_cases h : tst a = true <;> simp [h]

/-- **Invariant rule**: an invariant preserved by the body holds at exit, where the test fails. -/
theorem loopFin_inv (I : σ → Prop) (hI : ∀ a, I a → tst a = true → I (F a)) :
    ∀ a, I a → I (loopFin tst F rank hrank a) ∧ tst (loopFin tst F rank hrank a) = false := by
  intro a
  induction h : rank a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    intro ha
    rw [loopFin_eq]
    by_cases ht : tst a = true
    · rw [if_pos ht]; exact ih _ (h ▸ hrank a ht) _ rfl (hI a ha ht)
    · rw [if_neg ht]; exact ⟨ha, by simpa using ht⟩

/-- **Cost bound**: if test and body costs are at most `B` on states satisfying an invariant, the loop costs at most
`(rank + 1) · 2B`. -/
theorem loopCost_le (κ K : σ → ℝ≥0∞) (I : σ → Prop) (hI : ∀ a, I a → tst a = true → I (F a)) (B : ℝ≥0∞)
    (hB : ∀ a, I a → κ a ≤ B ∧ K a ≤ B) : ∀ a, I a → loopCost tst F rank hrank κ K a ≤ (rank a + 1) * (2 * B) := by
  intro a
  induction h : rank a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    intro ha
    rw [loopCost_eq]
    by_cases ht : tst a = true
    · rw [if_pos ht]
      have h1 := ih _ (h ▸ hrank a ht) _ rfl (hI a ha ht)
      have h2 : ((rank (F a) : ℝ≥0∞) + 1) ≤ n := by
        have := hrank a ht; rw [h] at this; exact_mod_cast this
      calc κ a + (K a + loopCost tst F rank hrank κ K (F a)) ≤ B + (B + (rank (F a) + 1) * (2 * B)) := by
            gcongr
            · exact (hB a ha).1
            · exact (hB a ha).2
        _ = (rank (F a) + 1 + 1) * (2 * B) := by ring
        _ ≤ (n + 1) * (2 * B) := by gcongr
    · rw [if_neg ht, add_zero]
      calc κ a ≤ B := (hB a ha).1
        _ ≤ 1 * (2 * B) := by rw [one_mul, two_mul]; exact le_add_self
        _ ≤ (n + 1) * (2 * B) := by gcongr; exact le_add_self

end Fin

variable {r : ℕ} {abs : List (Col r) → σ} {Inv : List (Col r) → Prop}

/-- **While loops** in deterministic abstract programs. -/
theorem DetA.while' (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) {A : ACode abs Inv} {F : σ → σ}
    {K : σ → ℝ≥0∞} (h : DetA A F K) (rank : σ → ℕ) (hrank : ∀ a, tst a = true → rank (F a) < rank a) :
    DetA (.loop tst κ impl A) (loopFin tst F rank hrank) (loopCost tst F rank hrank (fun a => κ a) K) :=
  DetA.loop tst κ impl h rank hrank _ (fun a => loopFin_eq tst F rank hrank a) _
    (fun a => le_of_eq (loopCost_eq tst F rank hrank (fun a => (κ a : ℝ≥0∞)) K a).symm)

theorem DetA.congr {A : ACode abs Inv} {F F' : σ → σ} {K K' : σ → ℝ≥0∞} (h : DetA A F K)
    (hF : ∀ a, F a = F' a) (hK : ∀ a, K a ≤ K' a) : DetA A F' K' :=
  fun a => ⟨by rw [← hF]; exact (h a).1, (h a).2.trans (hK a)⟩

/-- The negation of a test. -/
def TestImpl.not {tst : σ → Bool} {κ : σ → ℕ} (impl : TestImpl abs Inv tst κ) :
    TestImpl abs Inv (fun a => !tst a) κ :=
  ⟨impl.pre, impl.t, fun q => !impl.acc q, fun cs hcs => by
    obtain ⟨hl, hs, hc⟩ := impl.spec cs hcs
    refine ⟨hl, fun y hy => ?_, hc⟩
    obtain ⟨h1, h2, h3, h4⟩ := hs y hy
    exact ⟨h1, h2, by simp [h3], h4⟩⟩

/-- Monotonicity of the cost bound of an operation. -/
def OpImpl.mono {f : σ → σ} {κ κ' : σ → ℕ} (impl : OpImpl abs Inv f κ) (h : ∀ a, κ a ≤ κ' a) :
    OpImpl abs Inv f κ' :=
  ⟨impl.code, fun cs hcs => by
    obtain ⟨hl, hs, hc⟩ := impl.spec cs hcs
    exact ⟨hl, hs, hc.trans (by exact_mod_cast h _)⟩⟩

/-- Monotonicity of the cost bound of a test. -/
def TestImpl.mono {tst : σ → Bool} {κ κ' : σ → ℕ} (impl : TestImpl abs Inv tst κ) (h : ∀ a, κ a ≤ κ' a) :
    TestImpl abs Inv tst κ' :=
  ⟨impl.pre, impl.t, impl.acc, fun cs hcs => by
    obtain ⟨hl, hs, hc⟩ := impl.spec cs hcs
    exact ⟨hl, hs, hc.trans (by exact_mod_cast h _)⟩⟩

/-- An operation with an equal function. -/
def OpImpl.congr {f g : σ → σ} {κ : σ → ℕ} (impl : OpImpl abs Inv f κ) (h : ∀ a, f a = g a) :
    OpImpl abs Inv g κ :=
  ⟨impl.code, fun cs hcs => by
    obtain ⟨hl, hs, hc⟩ := impl.spec cs hcs
    exact ⟨fun G => by rw [hl, h], hs, hc⟩⟩

/-- A test with an equal function. -/
def TestImpl.congr {f g : σ → Bool} {κ : σ → ℕ} (impl : TestImpl abs Inv f κ) (h : ∀ a, f a = g a) :
    TestImpl abs Inv g κ :=
  ⟨impl.pre, impl.t, impl.acc, fun cs hcs => by
    obtain ⟨hl, hs, hc⟩ := impl.spec cs hcs
    exact ⟨hl, fun y hy => by obtain ⟨h1, h2, h3, h4⟩ := hs y hy; exact ⟨h1, h2, by rw [h3, h], h4⟩, hc⟩⟩

end RM

end RegularSampling
