/-
  M5, layer LN: LOOP programs. Deterministic programs over `a` natural-number variables with arithmetic
  expressions, conditionals and counted loops (`rep n s` runs `s` exactly `n` times; `n` is evaluated once). Their
  semantics `LS.exec` is a total Lean function, so algorithms are verified by ordinary reasoning about Lean
  functions.

  `LS.code ρ s t` compiles a program to N-level code: variable `i` lives in register `ρ i ∈ [1, t)`, register 0 is
  the test register and registers `≥ t` are scratch. On clean states (register 0 and the scratch registers zero) the
  code writes `exec s` into the variable registers, keeps every other register, and leaves the state clean. Its cost
  is at most `steps s · opc k B` when all values have at most `B` bits (`LS.code_det`).
-/
import RegularSampling.Machine.RM.NLib

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-! ### Deterministic at a point -/

section DetAt

variable {r : ℕ} {σ : Type} {abs : List (Col r) → σ} {Inv : List (Col r) → Prop}

/-- From `a`, the program deterministically reaches `b` at cost at most `K`. -/
def DetAt (A : ACode abs Inv) (a b : σ) (K : ℝ≥0∞) : Prop :=
  IsPt (A.aden a) b ∧ (A.aden a).cost 0 ≤ K

namespace DetAt

theorem seq {A₁ A₂ : ACode abs Inv} {a b c : σ} {K₁ K₂ : ℝ≥0∞} (h₁ : DetAt A₁ a b K₁) (h₂ : DetAt A₂ b c K₂) :
    DetAt (.seq A₁ A₂) a c (K₁ + K₂) := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [ACode.aden, tsum_bind, h₁.1 (fun x => ∑' y, (A₂.aden x).dist y * G y), h₂.1]
  · rw [ACode.aden, cost_bind, h₁.1 (fun x => (A₂.aden x).cost 0)]
    exact add_le_add h₁.2 h₂.2

theorem mono {A : ACode abs Inv} {a b b' : σ} {K K' : ℝ≥0∞} (h : DetAt A a b K) (hb : b = b') (hK : K ≤ K') :
    DetAt A a b' K' := ⟨hb ▸ h.1, h.2.trans hK⟩

theorem ite_true (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) {A₁ A₂ : ACode abs Inv} {a b : σ}
    {K : ℝ≥0∞} (h : DetAt A₁ a b K) (ht : tst a = true) : DetAt (.ite tst κ impl A₁ A₂) a b ((κ a : ℝ≥0∞) + K) := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [ACode.aden, tsum_work, if_pos ht]; exact h.1 G
  · rw [ACode.aden, ACode.cost_bind_work0, if_pos ht]; exact add_le_add le_rfl h.2

theorem ite_false (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) {A₁ A₂ : ACode abs Inv} {a b : σ}
    {K : ℝ≥0∞} (h : DetAt A₂ a b K) (ht : tst a = false) : DetAt (.ite tst κ impl A₁ A₂) a b ((κ a : ℝ≥0∞) + K) := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [ACode.aden, tsum_work, ht, if_neg Bool.false_ne_true]; exact h.1 G
  · rw [ACode.aden, ACode.cost_bind_work0, ht, if_neg Bool.false_ne_true]
    exact add_le_add le_rfl h.2

end DetAt

theorem DetOn.at {A : ACode abs Inv} {I : σ → Prop} {F : σ → σ} {K : σ → ℝ≥0∞} (h : DetOn A I F K) {a : σ}
    (ha : I a) : DetAt A a (F a) (K a) := h a ha

theorem DetA.at {A : ACode abs Inv} {F : σ → σ} {K : σ → ℝ≥0∞} (h : DetA A F K) (a : σ) : DetAt A a (F a) (K a) :=
  h a

end DetAt

/-! ### Syntax and semantics -/

/-- Binary operations. -/
inductive BOp
  | add | sub | mul | div | mod | lt

namespace BOp

/-- The function of a binary operation (`lt` gives `0` or `1`; division by `0` as in Lean). -/
def f : BOp → ℕ → ℕ → ℕ
  | add, x, y => x + y
  | sub, x, y => x - y
  | mul, x, y => x * y
  | div, x, y => x / y
  | mod, x, y => x % y
  | lt, x, y => (decide (x < y)).toNat

end BOp

/-- LOOP expressions over `a` variables. -/
inductive LE (a : ℕ) : Type
  | var (i : Fin a)
  | const (c : ℕ)
  | bin (o : BOp) (x y : LE a)

namespace LE

variable {a : ℕ}

/-- The value of an expression. -/
def eval (σ : Fin a → ℕ) : LE a → ℕ
  | var i => σ i
  | const c => c
  | bin o x y => o.f (x.eval σ) (y.eval σ)

/-- The number of N-level operations of the compiled expression. -/
def steps : LE a → ℕ
  | var _ => 1
  | const _ => 1
  | bin _ x y => x.steps + y.steps + 2

/-- The number of scratch registers used. -/
def depth : LE a → ℕ
  | var _ => 1
  | const _ => 1
  | bin _ x y => max x.depth (y.depth + 1)

/-- Every constant and every intermediate value has at most `B` bits. -/
def Bnd (σ : Fin a → ℕ) (B : ℕ) : LE a → Prop
  | var _ => True
  | const c => Nat.size c ≤ B
  | bin o x y => x.Bnd σ B ∧ y.Bnd σ B ∧ Nat.size (o.f (x.eval σ) (y.eval σ)) ≤ B

theorem size_eval {σ : Fin a → ℕ} {B : ℕ} (hσ : ∀ i, Nat.size (σ i) ≤ B) :
    ∀ {e : LE a}, e.Bnd σ B → Nat.size (e.eval σ) ≤ B
  | var i, _ => hσ i
  | const _, h => h
  | bin _ _ _, h => h.2.2

theorem one_le_depth : ∀ e : LE a, 1 ≤ e.depth
  | var _ => le_rfl
  | const _ => le_rfl
  | bin _ x _ => le_max_of_le_left (one_le_depth x)

end LE

/-- LOOP statements over `a` variables. -/
inductive LS (a : ℕ) : Type
  | skip
  | assign (i : Fin a) (e : LE a)
  | seq (s₁ s₂ : LS a)
  | ite (c : LE a) (s₁ s₂ : LS a)
  | rep (n : LE a) (s : LS a)

namespace LS

variable {a : ℕ}

/-- The semantics: `ite` tests `c ≠ 0`; `rep n s` runs `s` exactly `n` times. -/
def exec : LS a → (Fin a → ℕ) → Fin a → ℕ
  | skip, σ => σ
  | assign i e, σ => Function.update σ i (e.eval σ)
  | seq s₁ s₂, σ => s₂.exec (s₁.exec σ)
  | ite c s₁ s₂, σ => if c.eval σ ≠ 0 then s₁.exec σ else s₂.exec σ
  | rep n s, σ => (s.exec)^[n.eval σ] σ

/-- The operations of the iterations of a loop. -/
def repSteps (st : (Fin a → ℕ) → ℕ) (ex : (Fin a → ℕ) → Fin a → ℕ) : ℕ → (Fin a → ℕ) → ℕ
  | 0, _ => 1
  | N + 1, σ => st σ + 6 + repSteps st ex N (ex σ)

/-- The number of N-level operations (and tests) of the compiled program. -/
def steps : LS a → (Fin a → ℕ) → ℕ
  | skip, _ => 1
  | assign _ e, _ => e.steps + 2
  | seq s₁ s₂, σ => s₁.steps σ + s₂.steps (s₁.exec σ)
  | ite c s₁ s₂, σ => c.steps + 4 + if c.eval σ ≠ 0 then s₁.steps σ else s₂.steps σ
  | rep n s, σ => n.steps + 1 + repSteps s.steps s.exec (n.eval σ) σ

/-- The number of scratch registers used. -/
def depth : LS a → ℕ
  | skip => 0
  | assign _ e => e.depth
  | seq s₁ s₂ => max s₁.depth s₂.depth
  | ite c s₁ s₂ => max c.depth (max s₁.depth s₂.depth)
  | rep n s => max n.depth (max (s.depth + 1) 2)

/-- Every constant and every value computed has at most `B` bits. -/
def Bnd (B : ℕ) : LS a → (Fin a → ℕ) → Prop
  | skip, _ => True
  | assign _ e, σ => e.Bnd σ B
  | seq s₁ s₂, σ => s₁.Bnd B σ ∧ s₂.Bnd B (s₁.exec σ)
  | ite c s₁ s₂, σ => c.Bnd σ B ∧ if c.eval σ ≠ 0 then s₁.Bnd B σ else s₂.Bnd B σ
  | rep n s, σ => n.Bnd σ B ∧ ∀ i < n.eval σ, s.Bnd B ((s.exec)^[i] σ)

theorem exec_size {B : ℕ} : ∀ (s : LS a) (σ : Fin a → ℕ), (∀ i, Nat.size (σ i) ≤ B) → s.Bnd B σ →
    ∀ i, Nat.size (s.exec σ i) ≤ B
  | skip, σ, hσ, _ => hσ
  | assign j e, σ, hσ, h => fun i => by
    simp only [exec, Function.update_apply]
    split_ifs
    · exact LE.size_eval hσ h
    · exact hσ i
  | seq s₁ s₂, σ, hσ, h => exec_size s₂ _ (exec_size s₁ σ hσ h.1) h.2
  | ite c s₁ s₂, σ, hσ, h => by
    simp only [exec]
    have h2 := h.2
    split_ifs at h2 ⊢
    · exact exec_size s₁ σ hσ h2
    · exact exec_size s₂ σ hσ h2
  | rep n s, σ, hσ, h => by
    simp only [exec]
    suffices ∀ m ≤ n.eval σ, ∀ i, Nat.size ((s.exec)^[m] σ i) ≤ B from this _ le_rfl
    intro m
    induction m with
    | zero => intro _; exact hσ
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply']
      exact exec_size s _ (ih (by omega)) (h.2 m (by omega))

end LS

/-! ### Registers -/

section Reg

variable {k a : ℕ}

/-- Register `t`, clamped to the valuation. -/
def fr (k t : ℕ) : Fin (k + 1) := ⟨min t k, by omega⟩

theorem fr_val {t : ℕ} (h : t ≤ k) : (fr k t).val = t := by simp [fr, h]

theorem fr_ne {t t' : ℕ} (h : t ≤ k) (h' : t' ≤ k) (hne : t ≠ t') : fr k t ≠ fr k t' := by
  intro e; apply hne; rw [← fr_val h, ← fr_val h', e]

theorem fr_ne_zero {t : ℕ} (h : t ≤ k) (h0 : 1 ≤ t) : fr k t ≠ 0 := by
  intro e; have := fr_val h; rw [e] at this; simp at this; omega

open Classical in
/-- The valuation `ν` with the variables (registers `ρ i`) replaced by `σ`. -/
def put (ρ : Fin a → Fin (k + 1)) (ν : Val (k + 1)) (σ : Fin a → ℕ) : Val (k + 1) := fun j =>
  if h : ∃ i, ρ i = j then σ h.choose else ν j

variable {ρ : Fin a → Fin (k + 1)}

theorem put_apply (hρ : Function.Injective ρ) (ν : Val (k + 1)) (σ : Fin a → ℕ) (i : Fin a) :
    put ρ ν σ (ρ i) = σ i := by
  have h : ∃ i', ρ i' = ρ i := ⟨i, rfl⟩
  simp only [put, dif_pos h]
  rw [hρ h.choose_spec]

theorem put_apply_of (ν : Val (k + 1)) (σ : Fin a → ℕ) {j : Fin (k + 1)} (hj : ∀ i, ρ i ≠ j) :
    put ρ ν σ j = ν j := by
  simp only [put]
  rw [dif_neg]
  rintro ⟨i, hi⟩
  exact hj i hi

theorem put_comp (hρ : Function.Injective ρ) (ν : Val (k + 1)) (σ : Fin a → ℕ) : put ρ ν σ ∘ ρ = σ :=
  funext fun i => put_apply hρ ν σ i

theorem put_self (hρ : Function.Injective ρ) (ν : Val (k + 1)) : put ρ ν (ν ∘ ρ) = ν := by
  funext j
  by_cases h : ∃ i, ρ i = j
  · obtain ⟨i, rfl⟩ := h; rw [put_apply hρ]; rfl
  · exact put_apply_of _ _ fun i hi => h ⟨i, hi⟩

theorem put_congr {ν ν' : Val (k + 1)} (σ : Fin a → ℕ) (h : ∀ j, (∀ i, ρ i ≠ j) → ν j = ν' j) :
    put ρ ν σ = put ρ ν' σ := by
  funext j
  by_cases hj : ∃ i, ρ i = j
  · simp only [put, dif_pos hj]
  · have hj' : ∀ i, ρ i ≠ j := fun i hi => hj ⟨i, hi⟩
    rw [put_apply_of _ _ hj', put_apply_of _ _ hj', h j hj']

theorem put_put (ν : Val (k + 1)) (σ σ' : Fin a → ℕ) : put ρ (put ρ ν σ) σ' = put ρ ν σ' :=
  put_congr σ' fun _ hj => put_apply_of _ _ hj

theorem update_put (hρ : Function.Injective ρ) (ν : Val (k + 1)) (σ : Fin a → ℕ) (i : Fin a) (x : ℕ) :
    Function.update (put ρ ν σ) (ρ i) x = put ρ ν (Function.update σ i x) := by
  funext j
  by_cases hj : ∃ i', ρ i' = j
  · obtain ⟨i', rfl⟩ := hj
    rw [put_apply hρ]
    by_cases hii : i' = i
    · subst hii; simp
    · rw [Function.update_of_ne (fun e => hii (hρ e)), put_apply hρ, Function.update_of_ne hii]
  · have hj' : ∀ i', ρ i' ≠ j := fun i' hi => hj ⟨i', hi⟩
    rw [put_apply_of _ _ hj', Function.update_of_ne (Ne.symm (hj' i)), put_apply_of _ _ hj']

theorem put_update_of (ν : Val (k + 1)) (σ : Fin a → ℕ) {j : Fin (k + 1)} (hj : ∀ i, ρ i ≠ j) (x : ℕ) :
    put ρ (Function.update ν j x) σ = Function.update (put ρ ν σ) j x := by
  funext j'
  by_cases h : j' = j
  · subst h; rw [Function.update_self, put_apply_of _ _ hj, Function.update_self]
  · rw [Function.update_of_ne h]
    by_cases hj' : ∃ i, ρ i = j'
    · simp only [put, dif_pos hj']
    · have hj'' : ∀ i, ρ i ≠ j' := fun i hi => hj' ⟨i, hi⟩
      rw [put_apply_of _ _ hj'', put_apply_of _ _ hj'', Function.update_of_ne h]

theorem msz_put {ν : Val (k + 1)} {σ : Fin a → ℕ} {B : ℕ} (hν : msz ν ≤ B) (hσ : ∀ i, Nat.size (σ i) ≤ B) :
    msz (put ρ ν σ) ≤ B := by
  refine msz_le_of _ _ fun j => ?_
  by_cases hj : ∃ i, ρ i = j
  · simp only [put, dif_pos hj]; exact hσ _
  · rw [put_apply_of _ _ fun i hi => hj ⟨i, hi⟩]; exact (size_le_msz ν j).trans hν

theorem size_comp_le {ν : Val (k + 1)} {B : ℕ} (hν : msz ν ≤ B) (i : Fin a) : Nat.size ((ν ∘ ρ) i) ≤ B :=
  (size_le_msz ν (ρ i)).trans hν

end Reg

/-! ### Operation costs -/

/-- The cost bound of one N-level operation or test on `k + 1` variables of at most `B` bits. -/
def opc (k B : ℕ) : ℕ := nK (nA (k + 1) B) ((k + 1) * (B + 1))

theorem nA_le_of {k c c' : ℕ} (h : c ≤ c') : nA k c ≤ nA k c' := by
  unfold nA; exact Nat.pow_le_pow_left (by omega) 12

theorem nK_le_opc {k B c : ℕ} {ν : Val (k + 1)} (hc : c ≤ B) (hν : msz ν ≤ B) :
    nK (nA (k + 1) c) (nsz ν) ≤ opc k B :=
  (nK_le_msz _ ν B hν).trans (nK_mono (nA_le_of hc) le_rfl)

theorem U_le_opc {k B : ℕ} {ν : Val (k + 1)} (hν : msz ν ≤ B) : U (nsz ν) ≤ opc k B :=
  (U_le_nK _ _ (one_le_nA _ _)).trans (nK_le_opc (Nat.zero_le B) hν)

/-- An N-level operation at a point. -/
theorem opAt {k B c : ℕ} {f : Val (k + 1) → Val (k + 1)}
    (impl : OpImpl (NAbs (k + 1)) (NInv (k + 1)) f (fun ν => nK (nA (k + 1) c) (nsz ν))) (hc : c ≤ B)
    {ν : Val (k + 1)} (hν : msz ν ≤ B) : DetAt (.op f _ impl) ν (f ν) (opc k B) :=
  ((DetA.op _ _ impl).at ν).mono rfl (by exact_mod_cast nK_le_opc hc hν)

namespace BOp

/-- The N-level instruction `ν i := ν j ⊙ ν l`. -/
def code {k : ℕ} : BOp → Fin (k + 1) → Fin (k + 1) → Fin (k + 1) → NCode (k + 1)
  | add, i, j, l => N.add i j l
  | sub, i, j, l => N.sub i j l
  | mul, i, j, l => N.mul i j l
  | div, i, j, l => N.div i j l
  | mod, i, j, l => N.mod i j l
  | lt, i, j, l => N.lt i j l

theorem codeAt {k B : ℕ} (o : BOp) (i j l : Fin (k + 1)) {ν : Val (k + 1)} (hν : msz ν ≤ B) :
    DetAt (o.code i j l) ν (Function.update ν i (o.f (ν j) (ν l))) (opc k B) := by
  cases o
  · exact opAt (nAddI i j l) (Nat.zero_le _) hν
  · exact opAt (nSubI i j l) (Nat.zero_le _) hν
  · exact opAt (nMulI i j l) (Nat.zero_le _) hν
  · exact opAt (nDivI i j l) (Nat.zero_le _) hν
  · exact opAt (nModI i j l) (Nat.zero_le _) hν
  · exact opAt (nLtI i j l) (Nat.zero_le _) hν

end BOp

/-! ### Compiling expressions -/

section Compile

variable {k a : ℕ} (ρ : Fin a → Fin (k + 1))

/-- Evaluate `e` into register `t`, using registers above `t` as scratch (and clearing them). -/
def LE.code : LE a → ℕ → NCode (k + 1)
  | .var i, t => N.copy (fr k t) (ρ i)
  | .const c, t => N.set (fr k t) c
  | .bin o x y, t => .seq (x.code t) (.seq (y.code (t + 1))
      (.seq (o.code (fr k t) (fr k t) (fr k (t + 1))) (N.set (fr k (t + 1)) 0)))

variable {ρ}

/-- **Expressions**: from a state whose registers `≥ t` are zero, the code writes the value of `e` into register
`t`, at cost at most `steps e · opc k B`. -/
theorem LE.codeAt (hρ0 : ∀ i, 0 < (ρ i).val) {B : ℕ} :
    ∀ (e : LE a) (t : ℕ), (∀ i, (ρ i).val < t) → t + e.depth ≤ k + 1 → ∀ ν : Val (k + 1),
      (∀ j : Fin (k + 1), t ≤ j.val → ν j = 0) → msz ν ≤ B → e.Bnd (ν ∘ ρ) B →
      DetAt (e.code ρ t) ν (Function.update ν (fr k t) (e.eval (ν ∘ ρ))) (e.steps * opc k B : ℕ)
  | .var i, t, _, _, ν, _, hν, _ => by
    refine (opAt (nCopyI (fr k t) (ρ i)) (Nat.zero_le B) hν).mono rfl ?_
    simp [LE.steps]
  | .const c, t, _, _, ν, _, hν, hb => by
    refine (opAt (nSetI (fr k t) c) hb hν).mono rfl ?_
    simp [LE.steps]
  | .bin o x y, t, hρt, hd, ν, hz, hν, hb => by
    simp only [LE.depth] at hd
    have hdx := LE.one_le_depth x
    have hdy := LE.one_le_depth y
    have htk : t ≤ k := by omega
    have ht1k : t + 1 ≤ k := by omega
    have hT : fr k t ≠ fr k (t + 1) := fr_ne htk ht1k (by omega)
    have hρT : ∀ i, ρ i ≠ fr k t := fun i e => by have := hρt i; rw [e, fr_val htk] at this; omega
    set vx := x.eval (ν ∘ ρ) with hvx
    set vy := y.eval (ν ∘ ρ) with hvy
    have hsx : Nat.size vx ≤ B := LE.size_eval (size_comp_le hν) hb.1
    have hsy : Nat.size vy ≤ B := LE.size_eval (size_comp_le hν) hb.2.1
    set ν₁ := Function.update ν (fr k t) vx with hν₁
    have hc₁ : ν₁ ∘ ρ = ν ∘ ρ := funext fun i => by simp [hν₁, Function.update_of_ne (hρT i)]
    have h₁ := LE.codeAt hρ0 x t hρt (by omega) ν hz hν hb.1
    have hm₁ : msz ν₁ ≤ B := msz_update_le' hν _ hsx
    have h₂ := LE.codeAt hρ0 y (t + 1) (fun i => by have := hρt i; omega) (by omega) ν₁
      (fun j hj => by
        rw [hν₁, Function.update_of_ne (fun e => by rw [e, fr_val htk] at hj; omega)]
        exact hz j (by omega)) hm₁ (by rw [hc₁]; exact hb.2.1)
    rw [hc₁, ← hvy] at h₂
    set ν₂ := Function.update ν₁ (fr k (t + 1)) vy with hν₂
    have hm₂ : msz ν₂ ≤ B := msz_update_le' hm₁ _ hsy
    have h₃ := BOp.codeAt (B := B) o (fr k t) (fr k t) (fr k (t + 1)) hm₂
    have e₂t : ν₂ (fr k t) = vx := by rw [hν₂, Function.update_of_ne hT, hν₁, Function.update_self]
    have e₂t1 : ν₂ (fr k (t + 1)) = vy := by rw [hν₂, Function.update_self]
    rw [e₂t, e₂t1] at h₃
    set ν₃ := Function.update ν₂ (fr k t) (o.f vx vy) with hν₃
    have hm₃ : msz ν₃ ≤ B := msz_update_le' hm₂ _ hb.2.2
    have h₄ := opAt (nSetI (fr k (t + 1)) 0) (B := B) (by simp) hm₃
    refine (h₁.seq (h₂.seq (h₃.seq h₄))).mono ?_ ?_
    · have hzt1 : ν (fr k (t + 1)) = 0 := hz _ (by rw [fr_val ht1k]; omega)
      funext j
      simp only [hν₃, hν₂, hν₁, Function.update_apply, LE.eval]
      by_cases h1 : j = fr k (t + 1)
      · subst h1; simp [Ne.symm hT, hzt1]
      · by_cases h2 : j = fr k t <;> simp [h1, h2, hT, hvx, hvy]
    · simp only [LE.steps]
      push_cast
      ring_nf
      exact le_rfl


/-! ### Compiling statements -/

/-- The body of a compiled loop: clear the test register, run `B`, decrement the counter in register `t`, and copy
it to the test register. -/
def repBody {k : ℕ} (B : NCode (k + 1)) (t : ℕ) : NCode (k + 1) :=
  .seq (N.set 0 0) (.seq B (.seq (N.set (fr k (t + 1)) 1) (.seq (N.sub (fr k t) (fr k t) (fr k (t + 1)))
    (.seq (N.set (fr k (t + 1)) 0) (N.copy 0 (fr k t))))))

variable (ρ) in
/-- Compile a statement with scratch registers from `t`. -/
def LS.code : LS a → ℕ → NCode (k + 1)
  | .skip, _ => N.copy 0 0
  | .assign i e, t => .seq (e.code ρ t) (.seq (N.copy (ρ i) (fr k t)) (N.set (fr k t) 0))
  | .seq s₁ s₂, t => .seq (s₁.code t) (s₂.code t)
  | .ite c s₁ s₂, t => .seq (c.code ρ t) (.seq (N.copy 0 (fr k t)) (.seq (N.set (fr k t) 0)
      (N.ite (.seq (N.set 0 0) (s₁.code t)) (.seq (N.set 0 0) (s₂.code t)))))
  | .rep n s, t => .seq (n.code ρ t) (.seq (N.copy 0 (fr k t)) (N.while_ (repBody (s.code (t + 1)) t)))

/-- A clean state: the test register and the scratch registers `≥ t` are zero. -/
def Clean (k t : ℕ) (ν : Val (k + 1)) : Prop := ν 0 = 0 ∧ ∀ j : Fin (k + 1), t ≤ j.val → ν j = 0


theorem clean_put (hρ0 : ∀ i, 0 < (ρ i).val) {t : ℕ} (hρt : ∀ i, (ρ i).val < t) {ν : Val (k + 1)}
    (hν : Clean k t ν) (σ : Fin a → ℕ) : Clean k t (put ρ ν σ) := by
  refine ⟨?_, fun j hj => ?_⟩
  · rw [put_apply_of _ _ fun i e => by have := hρ0 i; rw [e] at this; simp at this]; exact hν.1
  · rw [put_apply_of _ _ fun i e => by have := hρt i; rw [e] at this; omega]; exact hν.2 j hj

/-- **Statements**: from a clean state whose values have at most `B` bits, the compiled code writes `exec s` into the
variable registers, at cost at most `steps s · opc k B`. -/
theorem LS.codeAt (hρ : Function.Injective ρ) (hρ0 : ∀ i, 0 < (ρ i).val) {B : ℕ} (hB : 1 ≤ B) :
    ∀ (s : LS a) (t : ℕ), (∀ i, (ρ i).val < t) → 1 ≤ t → t + s.depth ≤ k + 1 → ∀ ν : Val (k + 1),
      Clean k t ν → msz ν ≤ B → s.Bnd B (ν ∘ ρ) →
      DetAt (s.code ρ t) ν (put ρ ν (s.exec (ν ∘ ρ))) (s.steps (ν ∘ ρ) * opc k B : ℕ)
  | .skip, t, _, _, _, ν, _, hν, _ => by
    refine (opAt (nCopyI (k := k + 1) 0 0) (Nat.zero_le B) hν).mono ?_ ?_
    · rw [LS.exec, put_self hρ]; simp
    · simp [LS.steps]
  | .assign i e, t, hρt, ht1, hd, ν, hc, hν, hb => by
    simp only [LS.depth] at hd
    have hde := LE.one_le_depth e
    have htk : t ≤ k := by omega
    have hρT : ∀ i, ρ i ≠ fr k t := fun i e => by have := hρt i; rw [e, fr_val htk] at this; omega
    have hνT : ν (fr k t) = 0 := hc.2 _ (by rw [fr_val htk])
    set v := e.eval (ν ∘ ρ) with hv
    have hsv : Nat.size v ≤ B := LE.size_eval (size_comp_le hν) hb
    have h₁ := LE.codeAt hρ0 e t hρt (by omega) ν hc.2 hν hb
    set ν₁ := Function.update ν (fr k t) v with hν₁
    have hm₁ : msz ν₁ ≤ B := msz_update_le' hν _ hsv
    have h₂ := opAt (nCopyI (ρ i) (fr k t)) (Nat.zero_le B) hm₁
    have e₁ : ν₁ (fr k t) = v := by rw [hν₁, Function.update_self]
    rw [e₁] at h₂
    set ν₂ := Function.update ν₁ (ρ i) v with hν₂
    have hm₂ : msz ν₂ ≤ B := msz_update_le' hm₁ _ hsv
    have h₃ := opAt (nSetI (fr k t) 0) (B := B) (by simp) hm₂
    refine (h₁.seq (h₂.seq h₃)).mono ?_ ?_
    · rw [LS.exec, ← update_put hρ, put_self hρ]
      funext j
      simp only [hν₂, hν₁, Function.update_apply]
      by_cases h1 : j = fr k t
      · subst h1; simp [Ne.symm (hρT i), hνT]
      · simp [h1, hv]
    · simp only [LS.steps]; push_cast; ring_nf; exact le_rfl
  | .seq s₁ s₂, t, hρt, ht1, hd, ν, hc, hν, hb => by
    simp only [LS.depth] at hd
    have h₁ := LS.codeAt hρ hρ0 hB s₁ t hρt ht1 (by omega) ν hc hν hb.1
    set ν₁ := put ρ ν (s₁.exec (ν ∘ ρ)) with hν₁
    have hc₁ : ν₁ ∘ ρ = s₁.exec (ν ∘ ρ) := put_comp hρ _ _
    have h₂ := LS.codeAt hρ hρ0 hB s₂ t hρt ht1 (by omega) ν₁ (clean_put hρ0 hρt hc _)
      (msz_put hν (LS.exec_size s₁ _ (size_comp_le hν) hb.1)) (by rw [hc₁]; exact hb.2)
    rw [hc₁] at h₂
    refine (h₁.seq h₂).mono ?_ ?_
    · rw [hν₁, put_put]; rfl
    · simp only [LS.steps]; push_cast; ring_nf; exact le_rfl
  | .ite c s₁ s₂, t, hρt, ht1, hd, ν, hc, hν, hb => by
    simp only [LS.depth] at hd
    have hdc := LE.one_le_depth c
    have htk : t ≤ k := by omega
    have hT0 : fr k t ≠ 0 := fr_ne_zero htk ht1
    have hνT : ν (fr k t) = 0 := hc.2 _ (by rw [fr_val htk])
    set v := c.eval (ν ∘ ρ) with hv
    have hsv : Nat.size v ≤ B := LE.size_eval (size_comp_le hν) hb.1
    have h₁ := LE.codeAt hρ0 c t hρt (by omega) ν hc.2 hν hb.1
    set ν₁ := Function.update ν (fr k t) v with hν₁
    have hm₁ : msz ν₁ ≤ B := msz_update_le' hν _ hsv
    have h₂ := opAt (nCopyI 0 (fr k t)) (Nat.zero_le B) hm₁
    have e₁ : ν₁ (fr k t) = v := by rw [hν₁, Function.update_self]
    rw [e₁] at h₂
    set ν₂ := Function.update ν₁ 0 v with hν₂
    have hm₂ : msz ν₂ ≤ B := msz_update_le' hm₁ _ hsv
    have h₃ := opAt (nSetI (fr k t) 0) (B := B) (by simp) hm₂
    set ν₃ := Function.update ν₂ (fr k t) 0 with hν₃
    have hm₃ : msz ν₃ ≤ B := msz_update_le' hm₂ _ (by simp)
    have e₃ : ν₃ 0 = v := by rw [hν₃, Function.update_of_ne (Ne.symm hT0), hν₂, Function.update_self]
    have h₄ := opAt (nSetI (k := k + 1) 0 0) (B := B) (by simp) hm₃
    have e₄ : Function.update ν₃ 0 0 = ν := by
      funext j
      simp only [hν₃, hν₂, hν₁, Function.update_apply]
      by_cases h0 : j = 0
      · subst h0; simp [hc.1]
      · by_cases h1 : j = fr k t
        · subst h1; simp [hνT]
        · simp [h0, h1]
    rw [e₄] at h₄
    have hm₀ : msz ν₃ ≤ B := hm₃
    have hU : (U (vsize (encN ν₃)) : ℝ≥0∞) ≤ opc k B := by exact_mod_cast U_le_opc hm₀
    by_cases hcv : v ≠ 0
    · have hs := LS.codeAt hρ hρ0 hB s₁ t hρt ht1 (by omega) ν hc hν (by simpa [LS.Bnd, ← hv, hcv] using hb.2)
      have hite := DetAt.ite_true (A₂ := .seq (N.set 0 0) (s₂.code ρ t)) _ _ (nTest k) (h₄.seq hs)
        (by simp [e₃, hcv])
      refine (h₁.seq (h₂.seq (h₃.seq hite))).mono ?_ ?_
      · simp [LS.exec, ← hv, hcv]
      · simp only [LS.steps, ← hv, hcv, ne_eq, not_false_eq_true, if_true]
        calc _ ≤ ((c.steps * opc k B : ℕ) : ℝ≥0∞) + (opc k B + (opc k B + (opc k B +
              (opc k B + ((LS.steps s₁ (ν ∘ ρ) * opc k B : ℕ) : ℝ≥0∞))))) := by gcongr
          _ = _ := by push_cast; ring
    · have hcv' : v = 0 := by simpa using hcv
      have hs := LS.codeAt hρ hρ0 hB s₂ t hρt ht1 (by omega) ν hc hν (by simpa [LS.Bnd, ← hv, hcv'] using hb.2)
      have hite := DetAt.ite_false (A₁ := .seq (N.set 0 0) (s₁.code ρ t)) _ _ (nTest k) (h₄.seq hs)
        (by simp [e₃, hcv'])
      refine (h₁.seq (h₂.seq (h₃.seq hite))).mono ?_ ?_
      · simp [LS.exec, ← hv, hcv']
      · simp only [LS.steps, ← hv, hcv', ne_eq, not_true_eq_false, if_false]
        calc _ ≤ ((c.steps * opc k B : ℕ) : ℝ≥0∞) + (opc k B + (opc k B + (opc k B +
              (opc k B + ((LS.steps s₂ (ν ∘ ρ) * opc k B : ℕ) : ℝ≥0∞))))) := by gcongr
          _ = _ := by push_cast; ring
  | .rep n s, t, hρt, ht1, hd, ν, hc, hν, hb => by
    simp only [LS.depth] at hd
    have hdn := LE.one_le_depth n
    have htk : t ≤ k := by omega
    have ht1k : t + 1 ≤ k := by omega
    have hT0 : fr k t ≠ 0 := fr_ne_zero htk ht1
    have hT10 : fr k (t + 1) ≠ 0 := fr_ne_zero ht1k (by omega)
    have hTT1 : fr k t ≠ fr k (t + 1) := fr_ne htk ht1k (by omega)
    have hρT : ∀ i, ρ i ≠ fr k t := fun i e => by have := hρt i; rw [e, fr_val htk] at this; omega
    have hρT1 : ∀ i, ρ i ≠ fr k (t + 1) := fun i e => by have := hρt i; rw [e, fr_val ht1k] at this; omega
    have hρ0' : ∀ i, ρ i ≠ 0 := fun i e => by have := hρ0 i; rw [e] at this; simp at this
    have hνT : ν (fr k t) = 0 := hc.2 _ (by rw [fr_val htk])
    set N := n.eval (ν ∘ ρ) with hN
    have hsN : Nat.size N ≤ B := LE.size_eval (size_comp_le hν) hb.1
    have h₁ := LE.codeAt hρ0 n t hρt (by omega) ν hc.2 hν hb.1
    set ν₁ := Function.update ν (fr k t) N with hν₁
    have hm₁ : msz ν₁ ≤ B := msz_update_le' hν _ hsN
    have h₂ := opAt (nCopyI 0 (fr k t)) (Nat.zero_le B) hm₁
    have e₁ : ν₁ (fr k t) = N := by rw [hν₁, Function.update_self]
    rw [e₁] at h₂
    set ν₂ := Function.update ν₁ 0 N with hν₂
    have hm₂ : msz ν₂ ≤ B := msz_update_le' hm₁ _ hsN
    set ex := s.exec with hex
    -- the loop invariant, body function and potential
    let I : Val (k + 1) → Prop := fun μ => μ 0 = μ (fr k t) ∧
      (∀ j : Fin (k + 1), t + 1 ≤ j.val → μ j = 0) ∧ msz μ ≤ B ∧ ∀ i < μ (fr k t), s.Bnd B (ex^[i] (μ ∘ ρ))
    let Fb : Val (k + 1) → Val (k + 1) := fun μ =>
      Function.update (Function.update (put ρ μ (ex (μ ∘ ρ))) (fr k t) (μ (fr k t) - 1)) 0 (μ (fr k t) - 1)
    let Kb : Val (k + 1) → ℝ≥0∞ := fun μ => ((s.steps (μ ∘ ρ) + 5) * opc k B : ℕ)
    have hFbT : ∀ μ, Fb μ (fr k t) = μ (fr k t) - 1 := fun μ => by simp [Fb, hT0]
    have hFb0 : ∀ μ, Fb μ 0 = μ (fr k t) - 1 := fun μ => by simp [Fb]
    have hFbρ : ∀ μ, Fb μ ∘ ρ = ex (μ ∘ ρ) := fun μ => funext fun i => by
      simp only [Fb, Function.comp_apply, Function.update_of_ne (hρ0' i), Function.update_of_ne (hρT i),
        put_apply hρ]
    have hFbo : ∀ μ j, j ≠ 0 → j ≠ fr k t → (∀ i, ρ i ≠ j) → Fb μ j = μ j := fun μ j h0 hT hj => by
      simp only [Fb, Function.update_of_ne h0, Function.update_of_ne hT, put_apply_of _ _ hj]
    have hbody : DetOn (repBody (s.code ρ (t + 1)) t) (fun μ => I μ ∧ decide (μ 0 ≠ 0) = true) Fb Kb := by
      rintro μ ⟨⟨hI0, hIz, hIm, hIb⟩, ht⟩
      have hμ0 : μ 0 ≠ 0 := by simpa using ht
      have hμT : 0 < μ (fr k t) := by rw [← hI0]; omega
      have g₁ := opAt (nSetI (k := k + 1) 0 0) (B := B) (by simp) hIm
      set μ₁ := Function.update μ 0 0 with hμ₁
      have hm₁' : msz μ₁ ≤ B := msz_update_le' hIm _ (by simp)
      have hc₁ : μ₁ ∘ ρ = μ ∘ ρ := funext fun i => by simp [hμ₁, Function.update_of_ne (hρ0' i)]
      have hcl : Clean k (t + 1) μ₁ := ⟨by simp [hμ₁], fun j hj => by
        rw [hμ₁, Function.update_of_ne (fun e => by rw [e] at hj; simp at hj)]; exact hIz j hj⟩
      have g₂ := LS.codeAt hρ hρ0 hB s (t + 1) (fun i => by have := hρt i; omega) (by omega) (by omega) μ₁ hcl
        hm₁' (by rw [hc₁]; exact hIb 0 hμT)
      rw [hc₁] at g₂
      set μ₂ := put ρ μ₁ (ex (μ ∘ ρ)) with hμ₂
      have hm₂' : msz μ₂ ≤ B := msz_put hm₁' (LS.exec_size s _ (size_comp_le hIm) (hIb 0 hμT))
      have g₃ := opAt (nSetI (fr k (t + 1)) 1) (B := B) (by simpa using hB) hm₂'
      set μ₃ := Function.update μ₂ (fr k (t + 1)) 1 with hμ₃
      have hm₃ : msz μ₃ ≤ B := msz_update_le' hm₂' _ (by simpa using hB)
      have g₄ := opAt (nSubI (fr k t) (fr k t) (fr k (t + 1))) (Nat.zero_le B) hm₃
      have e₃T : μ₃ (fr k t) = μ (fr k t) := by
        rw [hμ₃, Function.update_of_ne hTT1, hμ₂, put_apply_of _ _ hρT, hμ₁, Function.update_of_ne hT0]
      have e₃T1 : μ₃ (fr k (t + 1)) = 1 := by rw [hμ₃, Function.update_self]
      rw [e₃T, e₃T1] at g₄
      have hsT : Nat.size (μ (fr k t) - 1) ≤ B :=
        (Nat.size_le_size (Nat.sub_le _ _)).trans ((size_le_msz μ _).trans hIm)
      set μ₄ := Function.update μ₃ (fr k t) (μ (fr k t) - 1) with hμ₄
      have hm₄ : msz μ₄ ≤ B := msz_update_le' hm₃ _ hsT
      have g₅ := opAt (nSetI (fr k (t + 1)) 0) (B := B) (by simp) hm₄
      set μ₅ := Function.update μ₄ (fr k (t + 1)) 0 with hμ₅
      have hm₅ : msz μ₅ ≤ B := msz_update_le' hm₄ _ (by simp)
      have g₆ := opAt (nCopyI 0 (fr k t)) (Nat.zero_le B) hm₅
      have e₅T : μ₅ (fr k t) = μ (fr k t) - 1 := by rw [hμ₅, Function.update_of_ne hTT1, hμ₄, Function.update_self]
      rw [e₅T] at g₆
      refine (g₁.seq (g₂.seq (g₃.seq (g₄.seq (g₅.seq g₆))))).mono ?_ ?_
      · have hT1z : μ (fr k (t + 1)) = 0 := hIz _ (by rw [fr_val ht1k])
        have hP : μ₂ = Function.update (put ρ μ (ex (μ ∘ ρ))) 0 0 := by
          rw [hμ₂, hμ₁, put_update_of _ _ hρ0']
        have hPT1 : put ρ μ (ex (μ ∘ ρ)) (fr k (t + 1)) = 0 := by rw [put_apply_of _ _ hρT1, hT1z]
        funext j
        simp only [Fb, hμ₅, hμ₄, hμ₃, hP, Function.update_apply]
        by_cases hj0 : j = 0
        · subst hj0; simp
        · by_cases hjT : j = fr k t
          · subst hjT; simp [hT0, hTT1]
          · by_cases hjT1 : j = fr k (t + 1)
            · subst hjT1; simp [hT10, Ne.symm hTT1, hPT1]
            · simp [hj0, hjT, hjT1]
      · simp only [Kb]; push_cast; ring_nf; exact le_rfl
    have hIp : ∀ μ, I μ → decide (μ 0 ≠ 0) = true → I (Fb μ) := by
      rintro μ ⟨hI0, hIz, hIm, hIb⟩ ht
      have hμ0 : μ 0 ≠ 0 := by simpa using ht
      have hμT : 0 < μ (fr k t) := by rw [← hI0]; omega
      have hsT : Nat.size (μ (fr k t) - 1) ≤ B :=
        (Nat.size_le_size (Nat.sub_le _ _)).trans ((size_le_msz μ _).trans hIm)
      refine ⟨by rw [hFb0, hFbT], fun j hj => ?_, ?_, fun i hi => ?_⟩
      · rw [hFbo μ j (fun e => by rw [e] at hj; simp at hj) (fun e => by rw [e, fr_val htk] at hj; omega)
          (fun i e => by have := hρt i; rw [e] at this; omega)]
        exact hIz j hj
      · exact msz_update_le' (msz_update_le' (msz_put hIm (LS.exec_size s _ (size_comp_le hIm) (hIb 0 hμT))) _ hsT)
          _ hsT
      · rw [hFbρ, ← Function.iterate_succ_apply]
        rw [hFbT] at hi
        exact hIb (i + 1) (by omega)
    let fin : Val (k + 1) → Val (k + 1) := fun μ =>
      put ρ (Function.update (Function.update μ (fr k t) 0) 0 0) (ex^[μ (fr k t)] (μ ∘ ρ))
    let Φ : Val (k + 1) → ℝ≥0∞ := fun μ => ((LS.repSteps s.steps ex (μ (fr k t)) (μ ∘ ρ) * opc k B : ℕ) : ℝ≥0∞)
    have hloop := DetOn.loop (fun ν => decide (ν 0 ≠ 0)) (fun ν => U (vsize (encN ν))) (nTest k) I hbody hIp
      (fun μ => μ (fr k t))
      (fun μ hI ht => by
        have hμ0 : μ 0 ≠ 0 := by simpa using ht
        show Fb μ (fr k t) < μ (fr k t)
        rw [hFbT]; have := hI.1; omega)
      fin
      (fun μ hI => by
        by_cases hμ0 : μ 0 = 0
        · have hμT : μ (fr k t) = 0 := by rw [← hI.1, hμ0]
          simp only [hμ0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, fin, hμT,
            Function.iterate_zero, id_eq]
          have e1 : Function.update μ (fr k t) 0 = μ := Function.update_eq_self_iff.2 hμT.symm
          have e2 : Function.update μ 0 0 = μ := Function.update_eq_self_iff.2 hμ0.symm
          rw [e1, e2, put_self hρ]
        · have hμT : 0 < μ (fr k t) := by rw [← hI.1]; omega
          simp only [hμ0, ne_eq, not_false_eq_true, decide_true, if_true, fin, hFbT, hFbρ]
          rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hμT]
          refine put_congr _ fun j hj => ?_
          simp only [Function.update_apply]
          by_cases hj0 : j = 0
          · simp [hj0]
          · by_cases hjT : j = fr k t
            · simp [hjT]
            · simp only [hj0, hjT, if_false]; exact (hFbo μ j hj0 hjT hj).symm)
      Φ
      (fun μ hI => by
        have hU : (U (vsize (encN μ)) : ℝ≥0∞) ≤ opc k B := by exact_mod_cast U_le_opc hI.2.2.1
        by_cases hμ0 : μ 0 = 0
        · have hμT : μ (fr k t) = 0 := by rw [← hI.1, hμ0]
          simp only [hμ0, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, add_zero, Φ, hμT,
            LS.repSteps, one_mul]
          exact hU
        · obtain ⟨m, hm⟩ : ∃ m, μ (fr k t) = m + 1 := ⟨μ (fr k t) - 1, by have := hI.1; omega⟩
          simp only [hμ0, ne_eq, not_false_eq_true, decide_true, if_true, Φ, Kb, hFbT, hFbρ, hm, LS.repSteps,
            Nat.add_sub_cancel]
          calc (U (vsize (encN μ)) : ℝ≥0∞) + (((s.steps (μ ∘ ρ) + 5) * opc k B : ℕ) +
                ((LS.repSteps s.steps ex m (ex (μ ∘ ρ)) * opc k B : ℕ) : ℝ≥0∞))
              ≤ opc k B + (((s.steps (μ ∘ ρ) + 5) * opc k B : ℕ) +
                ((LS.repSteps s.steps ex m (ex (μ ∘ ρ)) * opc k B : ℕ) : ℝ≥0∞)) := by gcongr
            _ = _ := by push_cast; ring)
    have hIν : I ν₂ := by
      have e0 : ν₂ 0 = N := by rw [hν₂, Function.update_self]
      have eT : ν₂ (fr k t) = N := by rw [hν₂, Function.update_of_ne hT0, e₁]
      have hc₂ : ν₂ ∘ ρ = ν ∘ ρ := funext fun i => by
        simp [hν₂, hν₁, Function.update_of_ne (hρ0' i), Function.update_of_ne (hρT i)]
      refine ⟨by rw [e0, eT], fun j hj => ?_, hm₂, fun i hi => ?_⟩
      · rw [hν₂, Function.update_of_ne (fun e => by rw [e] at hj; simp at hj), hν₁,
          Function.update_of_ne (fun e => by rw [e, fr_val htk] at hj; omega)]
        exact hc.2 j (by omega)
      · rw [hc₂]; rw [eT] at hi; exact hb.2 i hi
    have h₃ := hloop.at hIν
    refine (h₁.seq (h₂.seq h₃)).mono ?_ ?_
    · have eT : ν₂ (fr k t) = N := by rw [hν₂, Function.update_of_ne hT0, e₁]
      have hc₂ : ν₂ ∘ ρ = ν ∘ ρ := funext fun i => by
        simp [hν₂, hν₁, Function.update_of_ne (hρ0' i), Function.update_of_ne (hρT i)]
      have hbase : Function.update (Function.update ν₂ (fr k t) 0) 0 0 = ν := by
        funext j
        simp only [hν₂, hν₁, Function.update_apply]
        by_cases hj0 : j = 0
        · subst hj0; simp [hc.1]
        · by_cases hjT : j = fr k t
          · subst hjT; simp [hνT]
          · simp [hj0, hjT]
      simp only [fin, eT, hc₂, hbase, LS.exec, ← hN, hex]
    · have eT : ν₂ (fr k t) = N := by rw [hν₂, Function.update_of_ne hT0, e₁]
      have hc₂ : ν₂ ∘ ρ = ν ∘ ρ := funext fun i => by
        simp [hν₂, hν₁, Function.update_of_ne (hρ0' i), Function.update_of_ne (hρT i)]
      simp only [Φ, eT, hc₂, LS.steps, ← hN]
      push_cast; ring_nf; exact le_rfl

/-- **Compiled LOOP programs** are deterministic on clean states with values of at most `B` bits. -/
theorem LS.code_det (hρ : Function.Injective ρ) (hρ0 : ∀ i, 0 < (ρ i).val) {B : ℕ} (hB : 1 ≤ B) (s : LS a) {t : ℕ}
    (hρt : ∀ i, (ρ i).val < t) (ht1 : 1 ≤ t) (hd : t + s.depth ≤ k + 1) :
    DetOn (s.code ρ t) (fun ν => Clean k t ν ∧ msz ν ≤ B ∧ s.Bnd B (ν ∘ ρ)) (fun ν => put ρ ν (s.exec (ν ∘ ρ)))
      (fun ν => (s.steps (ν ∘ ρ) * opc k B : ℕ)) :=
  fun ν hν => LS.codeAt hρ hρ0 hB s t hρt ht1 hd ν hν.1 hν.2.1 hν.2.2

end Compile

end

end RM

end RegularSampling
