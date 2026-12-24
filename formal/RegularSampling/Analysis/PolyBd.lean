/-
  Polynomially bounded sequences `f : ℕ → ℝ`: `0 ≤ f n ≤ C (n + 2)^p`. Closed under sums, products, powers and
  domination; used to collect the cost bounds of V.5 into one polynomial.
-/
import Mathlib

namespace RegularSampling

/-- `f` is nonnegative and at most `C (n + 2)^p`. -/
def PolyBd (f : ℕ → ℝ) : Prop := (∀ n, 0 ≤ f n) ∧ ∃ C p : ℕ, ∀ n, f n ≤ C * ((n : ℝ) + 2) ^ p

namespace PolyBd

theorem one_le_base (n : ℕ) : (1 : ℝ) ≤ (n : ℝ) + 2 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith

theorem pow_mono (n : ℕ) {p q : ℕ} (h : p ≤ q) : ((n : ℝ) + 2) ^ p ≤ ((n : ℝ) + 2) ^ q :=
  pow_le_pow_right₀ (one_le_base n) h

theorem const (c : ℝ) (hc : 0 ≤ c) : PolyBd (fun _ => c) :=
  ⟨fun _ => hc, ⌈c⌉₊, 0, fun n => by simp [Nat.le_ceil]⟩

theorem natConst (c : ℕ) : PolyBd (fun _ => (c : ℝ)) := const _ (Nat.cast_nonneg c)

theorem id : PolyBd (fun n => (n : ℝ)) :=
  ⟨fun n => Nat.cast_nonneg n, 1, 1, fun n => by simp⟩

theorem add {f g : ℕ → ℝ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd (fun n => f n + g n) := by
  obtain ⟨hf0, C₁, p₁, hf⟩ := hf
  obtain ⟨hg0, C₂, p₂, hg⟩ := hg
  refine ⟨fun n => add_nonneg (hf0 n) (hg0 n), C₁ + C₂, max p₁ p₂, fun n => ?_⟩
  have h1 := pow_mono n (le_max_left p₁ p₂)
  have h2 := pow_mono n (le_max_right p₁ p₂)
  have := hf n; have := hg n
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) C₁),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) C₂)]

theorem mul {f g : ℕ → ℝ} (hf : PolyBd f) (hg : PolyBd g) : PolyBd (fun n => f n * g n) := by
  obtain ⟨hf0, C₁, p₁, hf⟩ := hf
  obtain ⟨hg0, C₂, p₂, hg⟩ := hg
  refine ⟨fun n => mul_nonneg (hf0 n) (hg0 n), C₁ * C₂, p₁ + p₂, fun n => ?_⟩
  calc f n * g n ≤ (C₁ * ((n : ℝ) + 2) ^ p₁) * (C₂ * ((n : ℝ) + 2) ^ p₂) :=
        mul_le_mul (hf n) (hg n) (hg0 n) (by positivity)
    _ = _ := by push_cast; ring

theorem pow {f : ℕ → ℝ} (hf : PolyBd f) (k : ℕ) : PolyBd (fun n => f n ^ k) := by
  induction k with
  | zero => simpa using const 1 zero_le_one
  | succ k ih => simpa [pow_succ] using ih.mul hf

theorem mono {f g : ℕ → ℝ} (hg : PolyBd g) (h0 : ∀ n, 0 ≤ f n) (h : ∀ n, f n ≤ g n) : PolyBd f := by
  obtain ⟨-, C, p, hg⟩ := hg
  exact ⟨h0, C, p, fun n => (h n).trans (hg n)⟩

theorem natCast_id_add (a : ℕ) : PolyBd (fun n => (n : ℝ) + a) := id.add (natConst a)

/-- `2^{⌊log₂ n⌋} ≤ n + 1`. -/
theorem two_pow_log_le (n : ℕ) : 2 ^ Nat.log 2 n ≤ n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.pow_log_le_self 2 hn.ne').trans (Nat.le_succ n)

/-- `8^{max a (3 (log₂ n + 1))} ≤ 8^a + 512 (n + 1)^9`. -/
theorem eight_pow_m0 (a : ℕ) : PolyBd (fun n => ((8 ^ max a (3 * (Nat.log 2 n + 1)) : ℕ) : ℝ)) := by
  refine mono ((natConst (8 ^ a)).add ((natConst 512).mul ((natCast_id_add 1).pow 9))) (fun n => by positivity)
    (fun n => ?_)
  have h1 : 8 ^ max a (3 * (Nat.log 2 n + 1)) ≤ 8 ^ a + 8 ^ (3 * (Nat.log 2 n + 1)) := by
    rcases le_total a (3 * (Nat.log 2 n + 1)) with h | h
    · rw [max_eq_right h]; exact Nat.le_add_left _ _
    · rw [max_eq_left h]; exact Nat.le_add_right _ _
  have h2 : 8 ^ (3 * (Nat.log 2 n + 1)) ≤ 512 * (n + 1) ^ 9 := by
    have : 8 ^ (3 * (Nat.log 2 n + 1)) = 512 * (2 ^ Nat.log 2 n) ^ 9 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul]; ring_nf
    rw [this]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (two_pow_log_le n) 9)
  have : 8 ^ max a (3 * (Nat.log 2 n + 1)) ≤ 8 ^ a + 512 * (n + 1) ^ 9 := h1.trans (by omega)
  exact_mod_cast this

theorem m0_bd (a : ℕ) : PolyBd (fun n => ((max a (3 * (Nat.log 2 n + 1)) : ℕ) : ℝ)) := by
  refine mono ((natConst (a + 3)).add ((natConst 3).mul id)) (fun n => by positivity) (fun n => ?_)
  have h1 : Nat.log 2 n ≤ n := (Nat.log_le_self 2 n)
  have : max a (3 * (Nat.log 2 n + 1)) ≤ a + 3 + 3 * n := by omega
  exact_mod_cast this

/-- A polynomially bounded sequence is bounded by a polynomial with natural coefficients. -/
theorem exists_poly {f : ℕ → ℝ} (hf : PolyBd f) : ∃ r : Polynomial ℕ, ∀ n, f n ≤ ((r.eval n : ℕ) : ℝ) := by
  obtain ⟨-, C, p, h⟩ := hf
  refine ⟨Polynomial.C C * (Polynomial.X + 2) ^ p, fun n => (h n).trans (le_of_eq ?_)⟩
  simp

end PolyBd

end RegularSampling

namespace RegularSampling

/-- `f n ≤ C (n + 2)^p` for natural-number sequences. -/
def PolyBdN (f : ℕ → ℕ) : Prop := ∃ C p : ℕ, ∀ n, f n ≤ C * (n + 2) ^ p

namespace PolyBdN

theorem pow_mono (n : ℕ) {p q : ℕ} (h : p ≤ q) : (n + 2) ^ p ≤ (n + 2) ^ q :=
  Nat.pow_le_pow_right (by omega) h

theorem const (c : ℕ) : PolyBdN (fun _ => c) := ⟨c, 0, fun n => by simp⟩

theorem id : PolyBdN (fun n => n) := ⟨1, 1, fun n => by simp⟩

theorem add {f g : ℕ → ℕ} (hf : PolyBdN f) (hg : PolyBdN g) : PolyBdN (fun n => f n + g n) := by
  obtain ⟨C₁, p₁, hf⟩ := hf
  obtain ⟨C₂, p₂, hg⟩ := hg
  refine ⟨C₁ + C₂, max p₁ p₂, fun n => ?_⟩
  have h1 := Nat.mul_le_mul_left C₁ (pow_mono n (le_max_left p₁ p₂))
  have h2 := Nat.mul_le_mul_left C₂ (pow_mono n (le_max_right p₁ p₂))
  have := hf n; have := hg n
  show f n + g n ≤ _
  rw [add_mul]; omega

theorem mul {f g : ℕ → ℕ} (hf : PolyBdN f) (hg : PolyBdN g) : PolyBdN (fun n => f n * g n) := by
  obtain ⟨C₁, p₁, hf⟩ := hf
  obtain ⟨C₂, p₂, hg⟩ := hg
  refine ⟨C₁ * C₂, p₁ + p₂, fun n => ?_⟩
  calc f n * g n ≤ (C₁ * (n + 2) ^ p₁) * (C₂ * (n + 2) ^ p₂) := Nat.mul_le_mul (hf n) (hg n)
    _ = _ := by ring

theorem pow {f : ℕ → ℕ} (hf : PolyBdN f) (k : ℕ) : PolyBdN (fun n => f n ^ k) := by
  induction k with
  | zero => simpa using const 1
  | succ k ih => simpa [pow_succ] using ih.mul hf

theorem mono {f g : ℕ → ℕ} (hg : PolyBdN g) (h : ∀ n, f n ≤ g n) : PolyBdN f := by
  obtain ⟨C, p, hg⟩ := hg
  exact ⟨C, p, fun n => (h n).trans (hg n)⟩

theorem eight_pow_m0 (a : ℕ) : PolyBdN (fun n => 8 ^ max a (3 * (Nat.log 2 n + 1))) := by
  refine mono ((const (8 ^ a)).add ((const 512).mul ((id.add (const 1)).pow 9))) (fun n => ?_)
  have h1 : 8 ^ max a (3 * (Nat.log 2 n + 1)) ≤ 8 ^ a + 8 ^ (3 * (Nat.log 2 n + 1)) := by
    rcases le_total a (3 * (Nat.log 2 n + 1)) with h | h
    · rw [max_eq_right h]; exact Nat.le_add_left _ _
    · rw [max_eq_left h]; exact Nat.le_add_right _ _
  have h2 : 8 ^ (3 * (Nat.log 2 n + 1)) ≤ 512 * (n + 1) ^ 9 := by
    have : 8 ^ (3 * (Nat.log 2 n + 1)) = 512 * (2 ^ Nat.log 2 n) ^ 9 := by
      rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_mul]; ring_nf
    rw [this]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (PolyBd.two_pow_log_le n) 9)
  exact h1.trans (by omega)

theorem m0 (a : ℕ) : PolyBdN (fun n => max a (3 * (Nat.log 2 n + 1))) := by
  refine mono ((const (a + 3)).add ((const 3).mul id)) (fun n => ?_)
  have h1 : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  omega

theorem toReal {f : ℕ → ℕ} (hf : PolyBdN f) : PolyBd (fun n => (f n : ℝ)) := by
  obtain ⟨C, p, hf⟩ := hf
  refine ⟨fun n => Nat.cast_nonneg _, C, p, fun n => ?_⟩
  have := hf n
  show (f n : ℝ) ≤ _
  exact_mod_cast this

end PolyBdN

/-- Prove `PolyBdN f` for `f` built from `n`, constants, `+`, `*` and constant powers. -/
macro "polybd" : tactic => `(tactic| repeat' (first
  | with_reducible assumption
  | with_reducible exact PolyBdN.id
  | with_reducible refine PolyBdN.add ?_ ?_
  | with_reducible refine PolyBdN.mul ?_ ?_
  | with_reducible refine PolyBdN.pow ?_ _
  | with_reducible exact PolyBdN.const _))

end RegularSampling
