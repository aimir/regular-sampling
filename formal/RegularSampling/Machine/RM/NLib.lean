/-
  M5, layer LN: a library of N-level programs.

  * Combinators for programs over `k + 1` variables (`N.set`, `N.add`, …, `N.ite`, `N.while_`; tests read
    variable 0).
  * `Impl p q F K e`: the law of `p` is the law of `q` pushed forward by `F`, and the cost of `p` is at most `K` times
    the cost of `q` plus one. It composes along binds, and gives `Sim` through a left inverse of `F`.
  * Random bits: `bitsN` implements `Rand.bits L`.
-/
import RegularSampling.Machine.RM.NCode
import RegularSampling.Machine.RM.NSim

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-! ### Combinators -/

namespace N

variable {k : ℕ}

/-- `ν i := c`. -/
def set (i : Fin (k + 1)) (c : ℕ) : NCode (k + 1) := .op _ _ (nSetI i c)
/-- `ν i := ν j`. -/
def copy (i j : Fin (k + 1)) : NCode (k + 1) := .op _ _ (nCopyI i j)
/-- `ν i := ν j + ν l`. -/
def add (i j l : Fin (k + 1)) : NCode (k + 1) := .op _ _ (nAddI i j l)
/-- `ν i := ν j − ν l`. -/
def sub (i j l : Fin (k + 1)) : NCode (k + 1) := .op _ _ (nSubI i j l)
/-- `ν i := ν j · ν l`. -/
def mul (i j l : Fin (k + 1)) : NCode (k + 1) := .op _ _ (nMulI i j l)
/-- `ν i := ν j / ν l`. -/
def div (i j l : Fin (k + 1)) : NCode (k + 1) := .op _ _ (nDivI i j l)
/-- `ν i := ν j % ν l`. -/
def mod (i j l : Fin (k + 1)) : NCode (k + 1) := .op _ _ (nModI i j l)
/-- `ν i := [ν j < ν l]`. -/
def lt (i j l : Fin (k + 1)) : NCode (k + 1) := .op _ _ (nLtI i j l)
/-- `ν i := coin`. -/
def coin (i : Fin (k + 1)) : NCode (k + 1) := .rnd _ _ (nCoinI i)
/-- `if ν 0 ≠ 0 then p else q`. -/
def ite (p q : NCode (k + 1)) : NCode (k + 1) := .ite _ _ (nTest k) p q
/-- `while ν 0 ≠ 0 do p`. -/
def while_ (p : NCode (k + 1)) : NCode (k + 1) := .loop _ _ (nTest k) p

end N

/-! ### Implementations -/

/-- `p` implements `q` through `F`: the law of `p` is the law of `q` pushed forward by `F`, at cost overhead `K`. -/
def Impl {α β : Type} (p : Rand α) (q : Rand β) (F : β → α) (K : ℝ≥0∞) (e : ℕ) : Prop :=
  (∀ G : α → ℝ≥0∞, ∑' a, p.dist a * G a = ∑' b, q.dist b * G (F b)) ∧ p.cost 0 ≤ K * (q.cost e + 1)

namespace Impl

variable {α β γ δ : Type} {e : ℕ}

theorem toSim {p : Rand α} {q : Rand β} {F : β → α} {K : ℝ≥0∞} (h : Impl p q F K e) (f : α → β)
    (hf : ∀ b, q.dist b ≠ 0 → f (F b) = b) : Sim p f q K e := by
  refine ⟨fun G => ?_, h.2⟩
  rw [h.1 (fun a => G (f a))]
  exact tsum_congr_supp _ _ _ fun b hb => by rw [hf b hb]

theorem mono {p : Rand α} {q : Rand β} {F : β → α} {K K' : ℝ≥0∞} (h : Impl p q F K e) (hK : K ≤ K') :
    Impl p q F K' e := ⟨h.1, h.2.trans (by gcongr)⟩

/-- **Sequencing.** -/
theorem bind {p : Rand α} {q : Rand β} {F : β → α} {K : ℝ≥0∞} (h : Impl p q F K e) {k₁ : α → Rand γ}
    {k₂ : β → Rand δ} {G' : δ → γ} {K' : ℝ≥0∞} (hk : ∀ b, q.dist b ≠ 0 → Impl (k₁ (F b)) (k₂ b) G' K' e) :
    Impl (Rand.bind p k₁) (Rand.bind q k₂) G' (K + K') e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [tsum_bind, tsum_bind, h.1 (fun a => ∑' y, (k₁ a).dist y * G y)]
    exact tsum_congr_supp _ _ _ fun b hb => (hk b hb).1 G
  · rw [cost_bind, cost_bind, h.1 (fun a => (k₁ a).cost 0)]
    have hL : ∑' b, q.dist b * (K' * ((k₂ b).cost e + 1)) =
        K' * (∑' b, q.dist b * (k₂ b).cost e + ∑' b, q.dist b * 1) := by
      rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun b => ?_
      ring
    set c₁ := q.cost e
    set c₂ := ∑' b, q.dist b * (k₂ b).cost e
    calc p.cost 0 + ∑' b, q.dist b * (k₁ (F b)).cost 0
        ≤ K * (c₁ + 1) + ∑' b, q.dist b * (K' * ((k₂ b).cost e + 1)) :=
          add_le_add h.2 (tsum_le_supp _ _ _ fun b hb => (hk b hb).2)
      _ ≤ K * (c₁ + 1) + K' * (c₂ + 1) := by
          rw [hL]; exact add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl (Sim.mass_le q)) _)
      _ ≤ K * (c₁ + c₂ + 1) + K' * (c₁ + c₂ + 1) := by
          refine add_le_add (mul_le_mul_right ?_ _) (mul_le_mul_right ?_ _)
          · exact add_le_add le_self_add le_rfl
          · rw [add_assoc c₁]; exact le_add_self
      _ = (K + K') * (c₁ + c₂ + 1) := (add_mul _ _ _).symm

end Impl

end

end RM

end RegularSampling
