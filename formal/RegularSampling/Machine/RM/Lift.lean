/-
  M5: lifting abstract programs through a further abstraction. A program over the abstraction `abs` that is
  deterministic (or a fair coin) on the states satisfying an invariant `J`, and commutes with a map `g` there, becomes
  a single operation (or coin, or test) over the abstraction `g ∘ abs` with invariant `Inv ∧ J ∘ abs`. This stacks
  the layers registers → symbol stacks → value-stack VM.
-/
import RegularSampling.Machine.RM.Loop

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

variable {r : ℕ} {σ τ : Type} {abs : List (Col r) → σ} {Inv : List (Col r) → Prop}

/-- A property of the image of the target of a law holds on the whole support. -/
theorem supp_of_law {α : Type} (p : Rand α) (h : α → σ) (a₀ : σ)
    (hlaw : ∀ G : σ → ℝ≥0∞, ∑' y, p.dist y * G (h y) = G a₀) (J : σ → Prop) (hJ : J a₀) :
    ∀ y, p.dist y ≠ 0 → J (h y) := by
  classical
  intro y hy
  have e := hlaw fun a => if J a then 0 else 1
  rw [if_pos hJ, ENNReal.tsum_eq_zero] at e
  have := e y
  by_contra hn
  rw [if_neg hn, mul_one] at this
  exact hy this

/-- Support property from a law that is a fair mixture of two points. -/
theorem supp_of_law2 {α : Type} (p : Rand α) (h : α → σ) (a₀ a₁ : σ)
    (hlaw : ∀ G : σ → ℝ≥0∞, ∑' y, p.dist y * G (h y) = 2⁻¹ * G a₀ + 2⁻¹ * G a₁) (J : σ → Prop) (hJ₀ : J a₀)
    (hJ₁ : J a₁) : ∀ y, p.dist y ≠ 0 → J (h y) := by
  classical
  intro y hy
  have e := hlaw fun a => if J a then 0 else 1
  rw [if_pos hJ₀, if_pos hJ₁, mul_zero, add_zero, ENNReal.tsum_eq_zero] at e
  have := e y
  by_contra hn
  rw [if_neg hn, mul_one] at this
  exact hy this

namespace ACode

/-- **Lifting a deterministic program** to one operation of the next layer. -/
def liftOp (A : ACode abs Inv) (g : σ → τ) (J : σ → Prop) (F : σ → σ) (f : τ → τ) (κ : τ → ℕ)
    (hA : ∀ a, J a → IsPt (A.aden a) (F a) ∧ (A.aden a).cost 0 ≤ κ (g a))
    (hJ : ∀ a, J a → J (F a)) (hg : ∀ a, J a → g (F a) = f (g a)) :
    OpImpl (fun cs => g (abs cs)) (fun cs => Inv cs ∧ J (abs cs)) f κ :=
  ⟨A.code, fun cs ⟨hI, hJa⟩ => by
    obtain ⟨hl, hs, hc⟩ := refine A cs hI
    obtain ⟨hpt, hcost⟩ := hA _ hJa
    have law : ∀ G : σ → ℝ≥0∞, ∑' y, (A.code.den cs).dist y * G (abs y) = G (F (abs cs)) := fun G => by
      rw [hl, hpt]
    refine ⟨fun G => ?_, fun y hy => ⟨hs y hy, supp_of_law _ abs _ law J (hJ _ hJa) y hy⟩, hc.trans hcost⟩
    rw [law (fun a => G (g a)), hg _ hJa]⟩

/-- **Lifting a fair coin**: a program whose law at `a` is the fair mixture of `F false a` and `F true a`. -/
def liftRnd (A : ACode abs Inv) (g : σ → τ) (J : σ → Prop) (F : Bool → σ → σ) (f : Bool → τ → τ) (κ : τ → ℕ)
    (hA : ∀ a, J a → (∀ G : σ → ℝ≥0∞, ∑' x, (A.aden a).dist x * G x = 2⁻¹ * G (F false a) + 2⁻¹ * G (F true a)) ∧
      (A.aden a).cost 0 ≤ κ (g a))
    (hJ : ∀ a b, J a → J (F b a)) (hg : ∀ a b, J a → g (F b a) = f b (g a)) :
    RndImpl (fun cs => g (abs cs)) (fun cs => Inv cs ∧ J (abs cs)) f κ :=
  ⟨A.code, fun cs ⟨hI, hJa⟩ => by
    obtain ⟨hl, hs, hc⟩ := refine A cs hI
    obtain ⟨hlaw, hcost⟩ := hA _ hJa
    have law : ∀ G : σ → ℝ≥0∞, ∑' y, (A.code.den cs).dist y * G (abs y) =
        2⁻¹ * G (F false (abs cs)) + 2⁻¹ * G (F true (abs cs)) := fun G => by rw [hl, hlaw]
    refine ⟨fun G => ?_, fun y hy => ⟨hs y hy, supp_of_law2 _ abs _ _ law J (hJ _ _ hJa) (hJ _ _ hJa) y hy⟩,
      hc.trans hcost⟩
    rw [law (fun a => G (g a)), hg _ _ hJa, hg _ _ hJa]⟩

end ACode

/-- **Lifting a test.** -/
def TestImpl.lift {tst' : σ → Bool} {κ' : σ → ℕ} (T : TestImpl abs Inv tst' κ') (g : σ → τ) (J : σ → Prop)
    (tst : τ → Bool) (κ : τ → ℕ) (ht : ∀ a, J a → tst' a = tst (g a)) (hκ : ∀ a, J a → κ' a ≤ κ (g a)) :
    TestImpl (fun cs => g (abs cs)) (fun cs => Inv cs ∧ J (abs cs)) tst κ :=
  ⟨T.pre, T.t, T.acc, fun cs ⟨hI, hJa⟩ => by
    obtain ⟨hl, hs, hc⟩ := T.spec cs hI
    refine ⟨fun G => hl fun a => G (g a), fun y hy => ?_, hc.trans (by exact_mod_cast hκ _ hJa)⟩
    obtain ⟨h1, h2, h3, h4⟩ := hs y hy
    exact ⟨⟨h1, h2 ▸ hJa⟩, by rw [h2], by rw [h3, ht _ hJa], h4⟩⟩

end RM

end RegularSampling
