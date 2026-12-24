/-
  M5, layer LV: generic VM program templates.
  * `foldTop B`: consume the bits of the top item, running `B b` for each bit `b` on the rest of the stack (with the
    remaining bits still on top); the result is a left fold over the bits.
-/
import RegularSampling.Machine.RM.VMDet

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-! ### Folding over the bits of the top item -/

/-- The test "the top item is nonempty". -/
def kBit : Option (Option Bool) → Bool := fun o => o.any Option.isSome

/-- The test "the top item starts with `1`". -/
def kOne : Option (Option Bool) → Bool := fun o => o == some (some true)

/-- The fold's loop body: remove the first bit `b` of the top item, then run `B b`. -/
def foldBody (B : Bool → VCode) : VCode :=
  .ite _ _ (vmTest kOne) (.seq (.op _ _ tailBI) (B true)) (.seq (.op _ _ tailBI) (B false))

/-- **Fold over the top item**, then drop it. -/
def foldTop (B : Bool → VCode) : VCode := .seq (.loop _ _ (vmTest kBit) (foldBody B)) (.op _ _ dropI)

/-- The action of `foldTop` on value stacks. -/
def foldTopV (G : Bool → VS → VS) : VS → VS
  | [] => []
  | x :: t => x.foldl (fun t b => G b t) t

/-- The potential step bound along a fold; `β b ℓ t` bounds the body's steps when `ℓ` bits remain. -/
def foldN (G : Bool → VS → VS) (β : Bool → ℕ → VS → ℕ) : List Bool → VS → ℕ
  | [], _ => 0
  | b :: x, t => max (β b x.length t) (foldN G β x (G b t))

/-- The potential space bound along a fold; `σ b ℓ t` bounds the body's space when `ℓ` bits remain. -/
def foldS (G : Bool → VS → VS) (σ : Bool → ℕ → VS → ℕ) : List Bool → VS → ℕ
  | [], t => vsize t + 1
  | b :: x, t => max (x.length + 2 + vsize t) (max (σ b x.length t) (foldS G σ x (G b t)))

theorem le_foldS (G : Bool → VS → VS) (σ : Bool → ℕ → VS → ℕ) :
    ∀ (x : List Bool) (t : VS), vsize (x :: t) ≤ foldS G σ x t
  | [], t => by simp [foldS, vsize_cons]; omega
  | b :: x, t => by rw [foldS, vsize_cons]; simp

theorem foldS_fin (G : Bool → VS → VS) (σ : Bool → ℕ → VS → ℕ) :
    ∀ (x : List Bool) (t : VS), vsize (x.foldl (fun t b => G b t) t) + 1 ≤ foldS G σ x t
  | [], t => by simp [foldS]
  | b :: x, t => by
    rw [foldS, List.foldl_cons]
    exact (foldS_fin G σ x (G b t)).trans (le_max_of_le_right (le_max_right _ _))

end

end RM

end RegularSampling
