/-
  M5, layer LV: natural-number arithmetic on items (bits, least significant first). Reference functions in Lean with
  their value lemmas, and VM programs with specifications.
-/
import RegularSampling.Machine.RM.VMLin

namespace RegularSampling

namespace RM

noncomputable section

/-! ### Generic fold bounds -/

theorem foldN_const (G : Bool → VS → VS) (k : ℕ) : ∀ (x : List Bool) (t : VS), foldN G (fun _ _ => k) x t ≤ k
  | [], _ => Nat.zero_le _
  | b :: x, t => max_le le_rfl (foldN_const G k x (G b t))

theorem foldS_le_lin (G : Bool → VS → VS) (σ : Bool → ℕ → VS → ℕ) (pre : VS → Prop) (A g : ℕ) (hA : 1 ≤ A)
    (hpre : ∀ b t, pre t → pre (G b t)) (hσ : ∀ b ℓ t, pre t → σ b ℓ t ≤ A * (ℓ + vsize t + 1))
    (hg : ∀ b t, pre t → vsize (G b t) ≤ vsize t + g) :
    ∀ (x : List Bool) (t : VS), pre t → foldS G σ x t ≤ A * ((g + 2) * x.length + vsize t + 2)
  | [], t, _ => by simp [foldS]; nlinarith
  | b :: x, t, ht => by
    rw [foldS]
    have ih := foldS_le_lin G σ pre A g hA hpre hσ hg x (G b t) (hpre b t ht)
    have h1 := hσ b x.length t ht
    have h2 := hg b t ht
    simp only [List.length_cons]
    have key : ∀ X Y, X ≤ Y → X ≤ A * Y := fun X Y h => h.trans (Nat.le_mul_of_pos_left Y hA)
    rw [mul_add (g + 2) x.length 1, mul_one]
    have hl : x.length ≤ (g + 2) * x.length := Nat.le_mul_of_pos_left _ (by omega)
    refine max_le (key _ _ (by omega)) (max_le (h1.trans (Nat.mul_le_mul_left _ (by omega))) (ih.trans ?_))
    exact Nat.mul_le_mul_left _ (by omega)

/-! ### Values -/

@[simp] theorem bitsVal_nil : bitsVal [] = 0 := rfl

theorem bitsVal_cons' (a : Bool) (l : List Bool) : bitsVal (a :: l) = a.toNat + 2 * bitsVal l := by
  cases a <;> simp [bitsVal]

theorem bitsVal_append (l m : List Bool) : bitsVal (l ++ m) = bitsVal l + 2 ^ l.length * bitsVal m := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.cons_append, bitsVal_cons', bitsVal_cons', ih, List.length_cons, pow_succ]; ring

theorem bitsVal_replicate_false (k : ℕ) : bitsVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, bitsVal_cons', ih]; rfl

theorem bitsVal_pad (l : List Bool) (k : ℕ) : bitsVal (l ++ List.replicate k false) = bitsVal l := by
  rw [bitsVal_append, bitsVal_replicate_false]; simp

/-! ### Addition: reference -/

/-- One full-adder step: (sum bit, carry). -/
def addStep (a b c : Bool) : Bool × Bool := (xor (xor a b) c, (a && b) || (c && xor a b))

/-- The carry item. -/
def citem (c : Bool) : List Bool := if c then [true] else []

/-- The carry bit of an item. -/
def cbit (l : List Bool) : Bool := l.headD false

@[simp] theorem cbit_citem (c : Bool) : cbit (citem c) = c := by cases c <;> rfl

/-- Ripple-carry over the bits of `x`, with `y`'s bits (zero past its end): outputs in order, and the final carry. -/
def addLoop : List Bool → List Bool → Bool → List Bool × Bool
  | [], _, c => ([], c)
  | a :: x, y, c =>
    let p := addStep a (y.headD false) c
    let q := addLoop x y.tail p.2
    (p.1 :: q.1, q.2)

theorem addLoop_val : ∀ (x y : List Bool) (c : Bool), y.length ≤ x.length →
    bitsVal (addLoop x y c).1 + 2 ^ x.length * (addLoop x y c).2.toNat = bitsVal x + bitsVal y + c.toNat
  | [], y, c, h => by
    have : y = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; simp [addLoop]
  | a :: x, y, c, h => by
    simp only [addLoop]
    rcases y with _ | ⟨b, y⟩
    · have ih := addLoop_val x [] (addStep a false c).2 (by simp)
      simp only [List.headD_nil, List.tail_nil, bitsVal_cons', List.length_cons, pow_succ] at ih ⊢
      cases a <;> cases c <;> simp [addStep] at ih ⊢ <;> nlinarith
    · have ih := addLoop_val x y (addStep a b c).2 (by simpa using h)
      simp only [List.headD_cons, List.tail_cons, bitsVal_cons', List.length_cons, pow_succ] at ih ⊢
      cases a <;> cases b <;> cases c <;> simp [addStep] at ih ⊢ <;> nlinarith

theorem addLoop_length : ∀ (x y : List Bool) (c : Bool), (addLoop x y c).1.length = x.length
  | [], _, _ => rfl
  | a :: x, y, c => by simp [addLoop, addLoop_length x]

/-- Addition of bit lists. -/
def natAdd (x y : List Bool) : List Bool :=
  (addLoop (x ++ List.replicate y.length false) y false).1 ++ citem (addLoop (x ++ List.replicate y.length false) y false).2

theorem bitsVal_natAdd (x y : List Bool) : bitsVal (natAdd x y) = bitsVal x + bitsVal y := by
  have h := addLoop_val (x ++ List.replicate y.length false) y false (by simp)
  rw [bitsVal_pad] at h
  unfold natAdd
  rw [bitsVal_append, addLoop_length]
  cases hc : (addLoop (x ++ List.replicate y.length false) y false).2 <;>
    simp [hc, citem, bitsVal] at h ⊢ <;> omega

theorem length_natAdd (x y : List Bool) : (natAdd x y).length ≤ x.length + y.length + 1 := by
  unfold natAdd
  rw [List.length_append, addLoop_length]
  cases (addLoop (x ++ List.replicate y.length false) y false).2 <;> simp [citem]

end

end RM

end RegularSampling
