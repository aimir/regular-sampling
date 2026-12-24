/-
  M5: syntactic bit-size bounds for LOOP code.

  If all variables have at most `M` bits, an expression's value has at most `e.bb M` bits and all its intermediate
  values at most `e.bm M` bits. For straight-line statements (no `rep`), `s.bm M` bounds every value computed and
  `s.bv M` the variables afterwards. Cost bounds of blocks then reduce to evaluating these functions.
-/
import RegularSampling.Machine.RM.NRand

namespace RegularSampling

namespace RM

noncomputable section

namespace BOp

/-- A bit bound for the result of a binary operation from bit bounds of its arguments. -/
def bb : BOp → ℕ → ℕ → ℕ
  | add, x, y => max x y + 1
  | sub, x, _ => x
  | mul, x, y => x + y
  | div, x, _ => x
  | mod, x, _ => x
  | lt, _, _ => 1

theorem size_f_le (o : BOp) {a b x y : ℕ} (ha : Nat.size a ≤ x) (hb : Nat.size b ≤ y) :
    Nat.size (o.f a b) ≤ o.bb x y := by
  cases o
  · -- add
    show Nat.size (a + b) ≤ max x y + 1
    rw [Nat.size_le] at ha hb ⊢
    calc a + b < 2 ^ max x y + 2 ^ max x y := by
          have h1 : 2 ^ x ≤ 2 ^ max x y := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
          have h2 : 2 ^ y ≤ 2 ^ max x y := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
          omega
      _ = 2 ^ (max x y + 1) := by rw [pow_succ]; ring
  · -- sub
    exact (Nat.size_le_size (Nat.sub_le a b)).trans ha
  · -- mul
    show Nat.size (a * b) ≤ x + y
    rw [Nat.size_le] at ha hb ⊢
    calc a * b < 2 ^ x * 2 ^ y := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ (x + y) := (pow_add 2 x y).symm
  · exact (Nat.size_le_size (Nat.div_le_self a b)).trans ha
  · -- mod
    show Nat.size (a % b) ≤ x
    exact (Nat.size_le_size (Nat.mod_le a b)).trans ha
  · -- lt
    show Nat.size (decide (a < b)).toNat ≤ 1
    cases decide (a < b) <;> simp

theorem le_bb_left (o : BOp) (x y : ℕ) (h : o ≠ lt) : x ≤ o.bb x y := by
  cases o <;> simp_all [bb] <;> omega

end BOp

namespace LE

variable {a : ℕ}

/-- A bit bound for the value, when the variables have at most `M` bits. -/
def bb (M : ℕ) : LE a → ℕ
  | var _ => M
  | const c => Nat.size c
  | bin o x y => o.bb (x.bb M) (y.bb M)

/-- A bit bound for all intermediate values and constants. -/
def bm (M : ℕ) : LE a → ℕ
  | var _ => 0
  | const c => Nat.size c
  | bin o x y => max (max (x.bm M) (y.bm M)) (o.bb (x.bb M) (y.bb M))

theorem size_eval_le {σ : Fin a → ℕ} {M : ℕ} (hσ : ∀ i, Nat.size (σ i) ≤ M) :
    ∀ e : LE a, Nat.size (e.eval σ) ≤ e.bb M
  | var i => hσ i
  | const _ => le_rfl
  | bin o x y => o.size_f_le (size_eval_le hσ x) (size_eval_le hσ y)

theorem mb_le_bm {σ : Fin a → ℕ} {M : ℕ} (hσ : ∀ i, Nat.size (σ i) ≤ M) : ∀ e : LE a, e.mb σ ≤ e.bm M
  | var _ => le_rfl
  | const _ => le_rfl
  | bin o x y => by
    simp only [mb, bm]
    exact max_le_max (max_le_max (mb_le_bm hσ x) (mb_le_bm hσ y))
      (o.size_f_le (size_eval_le hσ x) (size_eval_le hσ y))

end LE

namespace LS

variable {a : ℕ}

/-- Straight-line statements (no counted loops). -/
def Straight : LS a → Prop
  | skip => True
  | assign _ _ => True
  | seq s₁ s₂ => s₁.Straight ∧ s₂.Straight
  | ite _ s₁ s₂ => s₁.Straight ∧ s₂.Straight
  | rep _ _ => False

/-- A bit bound for the variables after a straight-line statement. -/
def bv (M : ℕ) : LS a → ℕ
  | skip => M
  | assign _ e => max M (e.bb M)
  | seq s₁ s₂ => s₂.bv (s₁.bv M)
  | ite _ s₁ s₂ => max (s₁.bv M) (s₂.bv M)
  | rep _ _ => M

/-- A bit bound for everything a straight-line statement computes. -/
def bm (M : ℕ) : LS a → ℕ
  | skip => 0
  | assign _ e => e.bm M
  | seq s₁ s₂ => max (s₁.bm M) (s₂.bm (s₁.bv M))
  | ite c s₁ s₂ => max (c.bm M) (max (s₁.bm M) (s₂.bm M))
  | rep _ _ => 0

theorem le_bv (M : ℕ) : ∀ s : LS a, M ≤ s.bv M
  | skip => le_rfl
  | assign _ _ => le_max_left _ _
  | seq s₁ s₂ => (le_bv M s₁).trans (le_bv _ s₂)
  | ite _ s₁ _ => (le_bv M s₁).trans (le_max_left _ _)
  | rep _ _ => le_rfl

theorem bv_mono {M M' : ℕ} (h : M ≤ M') : ∀ s : LS a, s.bv M ≤ s.bv M'
  | skip => h
  | assign _ e => max_le_max h (by
      induction e with
      | var _ => exact h
      | const _ => exact le_rfl
      | bin o x y ihx ihy =>
        cases o <;> simp only [LE.bb, BOp.bb] <;> omega)
  | seq s₁ s₂ => bv_mono (bv_mono h s₁) s₂
  | ite _ s₁ s₂ => max_le_max (bv_mono h s₁) (bv_mono h s₂)
  | rep _ _ => h

/-- **Bit bounds of straight-line code.** -/
theorem size_exec_le {M : ℕ} : ∀ (s : LS a), s.Straight → ∀ σ : Fin a → ℕ, (∀ i, Nat.size (σ i) ≤ M) →
    (∀ i, Nat.size (s.exec σ i) ≤ s.bv M) ∧ s.mb σ ≤ s.bm M
  | skip, _, σ, hσ => ⟨hσ, by simp [mb]⟩
  | assign j e, _, σ, hσ => by
    refine ⟨fun i => ?_, LE.mb_le_bm hσ e⟩
    simp only [exec, Function.update_apply]
    split_ifs
    · exact (LE.size_eval_le hσ e).trans (le_max_right _ _)
    · exact (hσ i).trans (le_max_left _ _)
  | seq s₁ s₂, hs, σ, hσ => by
    obtain ⟨h1, h1'⟩ := size_exec_le s₁ hs.1 σ hσ
    obtain ⟨h2, h2'⟩ := size_exec_le s₂ hs.2 _ h1
    exact ⟨h2, max_le_max h1' h2'⟩
  | ite c s₁ s₂, hs, σ, hσ => by
    obtain ⟨h1, h1'⟩ := size_exec_le s₁ hs.1 σ hσ
    obtain ⟨h2, h2'⟩ := size_exec_le s₂ hs.2 σ hσ
    simp only [exec, mb]
    split_ifs
    · exact ⟨fun i => (h1 i).trans (le_max_left _ _),
        max_le_max (LE.mb_le_bm hσ c) (h1'.trans (le_max_left _ _))⟩
    · exact ⟨fun i => (h2 i).trans (le_max_right _ _),
        max_le_max (LE.mb_le_bm hσ c) (h2'.trans (le_max_right _ _))⟩
  | rep _ _, hs, _, _ => absurd hs id

end LS

/-- The bit bound of a straight-line block is at most `max b₀ (max (M + 1) (bm M))` when the variables have at most
`M` bits. -/
theorem bitsS_le_of_straight {a b₀ M : ℕ} (s : LS a) (hs : s.Straight) (σ : Fin a → ℕ)
    (hσ : ∀ i, Nat.size (σ i) ≤ M) : bitsS b₀ s σ ≤ max b₀ (max (M + 1) (s.bm M)) := by
  have h1 := (LS.size_exec_le s hs σ hσ).2
  have h2 : msz σ ≤ M := msz_le_of _ _ hσ
  unfold bitsS
  omega

end

end RM

end RegularSampling
