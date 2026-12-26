/-
  M5, certified numerics: an expression layer over HL.

  `Ex a b` are integer expressions over the variables (globals `v x`) and arrays of an HL state, with locals by de
  Bruijn index (`l k`), array reads, the HL operations, conditionals, left folds `fold o c₀ n e`
  (`c₀ o e(0) o ⋯ o e(n − 1)`, local `0` the index), iterations `iter c₀ n e` (`G (j + 1) = e(G j, j)`, locals `0`, `1`
  the accumulator and the index) and `lett e₁ e₂` (`e₂` with local `0 := e₁`). `ev` is their value.

  `comp e f E` computes `e` into the variable `f`, using only variables from `f` on as temporaries and the variables `E`
  for the locals. `comp_ok`: from a `Good` state realizing the locals, when the run stays within bounds (`Ok`: values
  and partial folds below `O`, indices below `L`, positive divisors, loop counts at most `K`), the compiled code is
  safe, computes `ev e`, keeps the variables below `f` and the arrays, and takes at most `cb K L e` operations.
  Statement level: assignments (`asgP`, `asg_HT`) and tables whose entries may read earlier entries (`tabP`,
  `tab_HT`).
-/
import RegularSampling.Machine.RM.HLTab

namespace RegularSampling

namespace RM

namespace HL

open Finset

variable {a b : ℕ} {O L : ℕ}

/-! ### Folds -/

/-- The left fold `c₀ o F 0 o ⋯ o F (n − 1)`. -/
def foldR (o : Op) (c₀ : ℤ) (F : ℕ → ℤ) : ℕ → ℤ
  | 0 => c₀
  | j + 1 => o.f (foldR o c₀ F j) (F j)

/-- Iteration: `G 0 = c₀`, `G (j + 1) = F (G j) j`. -/
def iterR (c₀ : ℤ) (F : ℤ → ℕ → ℤ) : ℕ → ℤ
  | 0 => c₀
  | j + 1 => F (iterR c₀ F j) j

theorem foldR_add (F : ℕ → ℤ) : ∀ n, foldR .add 0 F n = ∑ j ∈ range n, F j
  | 0 => rfl
  | n + 1 => by rw [foldR, foldR_add F n, sum_range_succ]; rfl

theorem foldR_mul (F : ℕ → ℤ) : ∀ n, foldR .mul 1 F n = ∏ j ∈ range n, F j
  | 0 => rfl
  | n + 1 => by rw [foldR, foldR_mul F n, prod_range_succ]; rfl

theorem foldR_congr {o : Op} {c₀ : ℤ} {F F' : ℕ → ℤ} {n : ℕ} (h : ∀ j < n, F j = F' j) :
    foldR o c₀ F n = foldR o c₀ F' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [foldR, foldR, ih fun j hj => h j (by omega), h n (by omega)]

theorem iterR_congr {c₀ : ℤ} {F F' : ℤ → ℕ → ℤ} {n : ℕ} (h : ∀ g, ∀ j < n, F g j = F' g j) :
    iterR c₀ F n = iterR c₀ F' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterR, iterR, ih fun g j hj => h g j (by omega), h _ n (by omega)]

/-! ### Expressions -/

/-- Expressions. -/
inductive Ex (a b : ℕ)
  | c (z : ℤ)
  | v (x : Fin a)
  | l (k : ℕ)
  | get (A : Fin b) (i : Ex a b)
  | op (o : Op) (e₁ e₂ : Ex a b)
  | ite (c e₁ e₂ : Ex a b)
  | fold (o : Op) (c₀ : ℤ) (n e : Ex a b)
  | iter (c₀ n e : Ex a b)
  | lett (e₁ e₂ : Ex a b)

namespace Ex

/-- The value. -/
def ev : Ex a b → List ℤ → St a b → ℤ
  | .c z, _, _ => z
  | .v x, _, σ => σ.s x
  | .l k, ρ, _ => ρ.getD k 0
  | .get A i, ρ, σ => σ.A A (i.ev ρ σ).toNat
  | .op o e₁ e₂, ρ, σ => o.f (e₁.ev ρ σ) (e₂.ev ρ σ)
  | .ite d e₁ e₂, ρ, σ => if d.ev ρ σ ≠ 0 then e₁.ev ρ σ else e₂.ev ρ σ
  | .fold o c₀ n e, ρ, σ => foldR o c₀ (fun j => e.ev ((j : ℤ) :: ρ) σ) (n.ev ρ σ).toNat
  | .iter c₀ n e, ρ, σ => iterR (c₀.ev ρ σ) (fun g j => e.ev (g :: (j : ℤ) :: ρ) σ) (n.ev ρ σ).toNat
  | .lett e₁ e₂, ρ, σ => e₂.ev (e₁.ev ρ σ :: ρ) σ

/-- The temporaries used. -/
def dep : Ex a b → ℕ
  | .c _ => 1
  | .v _ => 1
  | .l _ => 1
  | .get _ i => i.dep
  | .op _ e₁ e₂ => max e₁.dep (e₂.dep + 1)
  | .ite d e₁ e₂ => max d.dep (max e₁.dep e₂.dep)
  | .fold _ _ n e => max (n.dep + 1) (e.dep + 3)
  | .iter c₀ n e => max c₀.dep (max (n.dep + 1) (e.dep + 3))
  | .lett e₁ e₂ => max e₁.dep (e₂.dep + 1)

theorem dep_pos : ∀ e : Ex a b, 1 ≤ e.dep
  | .c _ | .v _ | .l _ => le_rfl
  | .get _ i => dep_pos i
  | .op _ e₁ _ => by have := dep_pos e₁; simp only [dep]; omega
  | .ite d _ _ => by have := dep_pos d; simp only [dep]; omega
  | .fold _ _ n _ => by simp only [dep]; omega
  | .iter c₀ _ _ => by have := dep_pos c₀; simp only [dep]; omega
  | .lett e₁ _ => by have := dep_pos e₁; simp only [dep]; omega

/-- The globals are below `g`. -/
def gv (g : ℕ) : Ex a b → Bool
  | .c _ => true
  | .v x => decide (x.val < g)
  | .l _ => true
  | .get _ i => i.gv g
  | .op _ e₁ e₂ => e₁.gv g && e₂.gv g
  | .ite d e₁ e₂ => d.gv g && e₁.gv g && e₂.gv g
  | .fold _ _ n e => n.gv g && e.gv g
  | .iter c₀ n e => c₀.gv g && n.gv g && e.gv g
  | .lett e₁ e₂ => e₁.gv g && e₂.gv g

/-- The locals are bound (`n` enclosing locals). -/
def lc : ℕ → Ex a b → Bool
  | _, .c _ => true
  | _, .v _ => true
  | n, .l k => decide (k < n)
  | n, .get _ i => i.lc n
  | n, .op _ e₁ e₂ => e₁.lc n && e₂.lc n
  | n, .ite d e₁ e₂ => d.lc n && e₁.lc n && e₂.lc n
  | n, .fold _ _ m e => m.lc n && e.lc (n + 1)
  | n, .iter c₀ m e => c₀.lc n && m.lc n && e.lc (n + 2)
  | n, .lett e₁ e₂ => e₁.lc n && e₂.lc (n + 1)

/-- **Runs within bounds**: constants, results of operations and partial folds below `O` in modulus, indices in
`[0, L)`, positive divisors, loop counts at most `K` (in the branches taken). -/
def Ok (O L K : ℕ) : Ex a b → List ℤ → St a b → Prop
  | .c z, _, _ => |z| < O
  | .v _, _, _ => True
  | .l _, _, _ => True
  | .get _ i, ρ, σ => Ok O L K i ρ σ ∧ 0 ≤ i.ev ρ σ ∧ i.ev ρ σ < L
  | .op o e₁ e₂, ρ, σ => Ok O L K e₁ ρ σ ∧ Ok O L K e₂ ρ σ ∧ |o.f (e₁.ev ρ σ) (e₂.ev ρ σ)| < O ∧
      ((o = .div ∨ o = .mod) → 0 < e₂.ev ρ σ)
  | .ite d e₁ e₂, ρ, σ => Ok O L K d ρ σ ∧ (d.ev ρ σ ≠ 0 → Ok O L K e₁ ρ σ) ∧ (d.ev ρ σ = 0 → Ok O L K e₂ ρ σ)
  | .fold o c₀ n e, ρ, σ => Ok O L K n ρ σ ∧ |c₀| < O ∧ (n.ev ρ σ).toNat ≤ K ∧
      ∀ j < (n.ev ρ σ).toNat, Ok O L K e ((j : ℤ) :: ρ) σ ∧
        |foldR o c₀ (fun i => e.ev ((i : ℤ) :: ρ) σ) (j + 1)| < O ∧ ((o = .div ∨ o = .mod) → 0 < e.ev ((j : ℤ) :: ρ) σ)
  | .iter c₀ n e, ρ, σ => Ok O L K c₀ ρ σ ∧ Ok O L K n ρ σ ∧ (n.ev ρ σ).toNat ≤ K ∧
      ∀ j < (n.ev ρ σ).toNat,
        Ok O L K e (iterR (c₀.ev ρ σ) (fun g i => e.ev (g :: (i : ℤ) :: ρ) σ) j :: (j : ℤ) :: ρ) σ
  | .lett e₁ e₂, ρ, σ => Ok O L K e₁ ρ σ ∧ Ok O L K e₂ (e₁.ev ρ σ :: ρ) σ

/-- The operation count with loop counts at most `K`. -/
def cb (K L : ℕ) : Ex a b → ℕ
  | .c _ => 80
  | .v _ => 80
  | .l _ => 80
  | .get _ i => i.cb K L + (100 + 12 * L)
  | .op _ e₁ e₂ => e₁.cb K L + e₂.cb K L + 80
  | .ite d e₁ e₂ => d.cb K L + 30 + max (e₁.cb K L) (e₂.cb K L)
  | .fold _ _ n e => n.cb K L + 100 + K * (e.cb K L + 92)
  | .iter c₀ n e => c₀.cb K L + n.cb K L + 20 + K * (e.cb K L + 92)
  | .lett e₁ e₂ => e₁.cb K L + e₂.cb K L + 80

end Ex

/-! ### Compilation -/

section Comp

variable [NeZero a]

/-- The variable with index `n` (for `n < a`). -/
def rg (n : ℕ) : Fin a := ⟨n % a, Nat.mod_lt _ (NeZero.pos a)⟩

theorem rg_val {n : ℕ} (h : n < a) : (rg n : Fin a).val = n := Nat.mod_eq_of_lt h

theorem rg_ne {n : ℕ} (h : n < a) {y : Fin a} (hy : y.val < n) : y ≠ rg n := fun e => by
  rw [e, rg_val h] at hy; omega

theorem rg_ne' {m n : ℕ} (hm : m < a) (hn : n < a) (h : m ≠ n) : (rg m : Fin a) ≠ rg n := fun e => h (by
  have := congrArg Fin.val e; rwa [rg_val hm, rg_val hn] at this)

/-- **The compiler**: `e` into `f`, temporaries from `f` on, locals in the variables `E`. -/
def comp : Ex a b → ℕ → List ℕ → HS a b
  | .c z, f, _ => .op (rg f) .add (.c z) (.c 0)
  | .v x, f, _ => .op (rg f) .add (.v x) (.c 0)
  | .l k, f, E => .op (rg f) .add (.v (rg (E.getD k 0))) (.c 0)
  | .get A i, f, E => .seq (comp i f E) (.get (rg f) A (.v (rg f)))
  | .op o e₁ e₂, f, E => .seq (comp e₁ f E) (.seq (comp e₂ (f + 1) E) (.op (rg f) o (.v (rg f)) (.v (rg (f + 1)))))
  | .ite d e₁ e₂, f, E => .seq (comp d f E) (.ite (.v (rg f)) (comp e₁ f E) (comp e₂ f E))
  | .fold o c₀ n e, f, E => .seq (comp n (f + 1) E) (.seq (.op (rg f) .add (.c c₀) (.c 0))
      (.loop (rg (f + 2)) (.v (rg (f + 1)))
        (.seq (comp e (f + 3) ((f + 2) :: E)) (.op (rg f) o (.v (rg f)) (.v (rg (f + 3)))))))
  | .iter c₀ n e, f, E => .seq (comp c₀ f E) (.seq (comp n (f + 1) E)
      (.loop (rg (f + 2)) (.v (rg (f + 1)))
        (.seq (comp e (f + 3) (f :: (f + 2) :: E)) (.op (rg f) .add (.v (rg (f + 3))) (.c 0)))))
  | .lett e₁ e₂, f, E => .seq (comp e₁ f E) (.seq (comp e₂ (f + 1) (f :: E)) (.op (rg f) .add (.v (rg (f + 1))) (.c 0)))

/-- The state `τ` realizes the state `σ` (below `g`, arrays) and the locals `ρ` in the variables `E` below `f`. -/
structure Rel (g f : ℕ) (E : List ℕ) (ρ : List ℤ) (σ τ : St a b) : Prop where
  gf : g ≤ f
  fa : f < a
  glob : ∀ y : Fin a, y.val < g → τ.s y = σ.s y
  arr : τ.A = σ.A
  len : E.length = ρ.length
  env : ∀ k < E.length, E.getD k 0 < f ∧ τ.s (rg (E.getD k 0)) = ρ.getD k 0

theorem Rel.mono {g f f' : ℕ} {E : List ℕ} {ρ : List ℤ} {σ τ τ' : St a b} (h : Rel g f E ρ σ τ) (hf : f ≤ f')
    (hfa : f' < a) (hs : ∀ y : Fin a, y.val < f → τ'.s y = τ.s y) (hA : τ'.A = τ.A) : Rel g f' E ρ σ τ' where
  gf := le_trans h.gf hf
  fa := hfa
  glob y hy := (hs y (lt_of_lt_of_le hy h.gf)).trans (h.glob y hy)
  arr := hA.trans h.arr
  len := h.len
  env k hk := by
    obtain ⟨h1, h2⟩ := h.env k hk
    exact ⟨lt_of_lt_of_le h1 hf, (hs _ (by rw [rg_val (by have := h.fa; omega)]; exact h1)).trans h2⟩

theorem Rel.push {g f f' r : ℕ} {E : List ℕ} {ρ : List ℤ} {σ τ : St a b} {v : ℤ} (h : Rel g f E ρ σ τ)
    (hf : f ≤ f') (hfa : f' < a) (hr : r < f') (hv : τ.s (rg r) = v) : Rel g f' (r :: E) (v :: ρ) σ τ where
  gf := le_trans h.gf hf
  fa := hfa
  glob := h.glob
  arr := h.arr
  len := by simp [h.len]
  env k hk := by
    rcases k with _ | k
    · exact ⟨hr, hv⟩
    · simp only [List.getD_cons_succ, List.length_cons] at hk ⊢
      obtain ⟨h1, h2⟩ := h.env k (by omega)
      exact ⟨by omega, h2⟩

omit [NeZero a] in
/-- **Loops with a count per round.** -/
theorem HT.loopN (hO : 1 ≤ O) {P Q : St a b → Prop} (x : Fin a) (n : Arg a) (s : HS a b) (N : ℕ) (S : ℕ → ℕ)
    (I : ℕ → St a b → Prop)
    (h0 : ∀ σ, Good O L σ → P σ →
      |n.eval (setS σ x 0).s| < O ∧ (n.eval (setS σ x 0).s).toNat = N ∧ I 0 (setS σ x 0))
    (hb : ∀ j < N, HT O L (I j) s (fun τ => |τ.s x + 1| < O ∧ I (j + 1) (setS τ x (τ.s x + 1))) (S j))
    (hQ : ∀ τ, I N τ → Q τ) : HT O L P (.loop x n s) Q (20 + ∑ j ∈ range N, (S j + 12)) := by
  intro σ hg hp
  obtain ⟨hn, hN, hI0⟩ := h0 σ hg hp
  set σ0 := setS σ x 0
  have hg0 : Good O L σ0 := Good_setS hg x (by simp; omega)
  have hit : ∀ j ≤ N, Good O L ((HS.body x s)^[j] σ0) ∧ I j ((HS.body x s)^[j] σ0) := by
    intro j hj
    induction j with
    | zero => exact ⟨hg0, hI0⟩
    | succ j ih =>
      obtain ⟨g, i⟩ := ih (by omega)
      obtain ⟨a1, ⟨b1, b2⟩, -⟩ := hb j (by omega) _ g i
      rw [Function.iterate_succ_apply']
      exact ⟨Good_setS (good_exec hO g a1) x b1, b2⟩
  refine ⟨⟨hn, fun j hj => ?_⟩, ?_, ?_⟩
  · rw [hN] at hj
    obtain ⟨g, i⟩ := hit j hj.le
    obtain ⟨a1, ⟨b1, -⟩, -⟩ := hb j hj _ g i
    exact ⟨a1, b1⟩
  · rw [HS.exec_loop, hN]
    exact hQ _ (hit N le_rfl).2
  · show 20 + ∑ j ∈ Finset.range (n.eval σ0.s).toNat, (s.steps L ((HS.body x s)^[j] σ0) + 12) ≤ _
    rw [hN]
    have : ∑ j ∈ Finset.range N, (s.steps L ((HS.body x s)^[j] σ0) + 12) ≤ ∑ j ∈ Finset.range N, (S j + 12) :=
      Finset.sum_le_sum fun j hj => by
        have hj' := Finset.mem_range.1 hj
        obtain ⟨g, i⟩ := hit j hj'.le
        have := (hb j hj' _ g i).2.2
        omega
    omega

omit [NeZero a] in
theorem sum_le_mul {N K C : ℕ} (hN : N ≤ K) (S : ℕ → ℕ) (hS : ∀ j < N, S j ≤ C) :
    ∑ j ∈ range N, (S j + 12) ≤ K * (C + 12) := by
  calc ∑ j ∈ range N, (S j + 12) ≤ ∑ _j ∈ range N, (C + 12) :=
        sum_le_sum fun j hj => by have := hS j (mem_range.1 hj); omega
    _ = N * (C + 12) := by simp
    _ ≤ K * (C + 12) := Nat.mul_le_mul_right _ hN


omit [NeZero a] in
theorem safe_op_iff (x : Fin a) (o : Op) (y z : Arg a) (σ : St a b) :
    (HS.op x o y z).Safe O L σ ↔ |y.eval σ.s| < O ∧ |z.eval σ.s| < O ∧ |o.f (y.eval σ.s) (z.eval σ.s)| < O ∧
      ((o = .div ∨ o = .mod) → 0 < z.eval σ.s) := Iff.rfl

omit [NeZero a] in
/-- A copy `x := y + 0`. -/
theorem copy_facts {x : Fin a} {y : Arg a} {σ : St a b} (hO : 1 ≤ O) (hy : |y.eval σ.s| < O) :
    (HS.op x .add y (.c 0)).Safe O L σ ∧ ((HS.op x .add y (.c 0)).exec σ).s x = y.eval σ.s ∧
      (∀ z : Fin a, z ≠ x → ((HS.op x .add y (.c 0)).exec σ).s z = σ.s z) ∧
      ((HS.op x .add y (.c 0)).exec σ).A = σ.A ∧ (HS.op x .add y (.c 0)).steps L σ = 80 := by
  refine ⟨⟨hy, by simp; omega, by simpa [Op.f] using hy, by simp⟩, by simp [Op.f], fun z hz => ?_, rfl, rfl⟩
  simp only [exec_op]; exact setS_s_ne _ hz _

open Ex in
/-- **Correctness of the compiler.** -/
theorem comp_ok (hO : 1 ≤ O) (g K : ℕ) : ∀ (e : Ex a b) (f : ℕ) (E : List ℕ) (ρ : List ℤ) (σ τ : St a b),
    e.gv g = true → e.lc E.length = true → f + e.dep ≤ a → Rel g f E ρ σ τ → Good O L τ → e.Ok O L K ρ σ →
    (comp e f E).Safe O L τ ∧ ((comp e f E).exec τ).s (rg f) = e.ev ρ σ ∧
      (∀ y : Fin a, y.val < f → ((comp e f E).exec τ).s y = τ.s y) ∧ ((comp e f E).exec τ).A = τ.A ∧
      (comp e f E).steps L τ ≤ e.cb K L := by
  intro e
  induction e with
  | c z =>
    intro f E ρ σ τ _ _ _ hR hg hok
    obtain ⟨h1, h2, h3, h4, h5⟩ := copy_facts (x := rg f) (y := .c z) (σ := τ) (L := L) hO (show |z| < O from hok)
    exact ⟨h1, h2, fun y hy => h3 y (rg_ne hR.fa hy), h4, h5.le⟩
  | v x =>
    intro f E ρ σ τ hgv _ _ hR hg _
    have hx : x.val < g := by simpa [gv] using hgv
    obtain ⟨h1, h2, h3, h4, h5⟩ := copy_facts (x := rg f) (y := .v x) (σ := τ) (L := L) hO (hg.1 x)
    exact ⟨h1, h2.trans (hR.glob x hx), fun y hy => h3 y (rg_ne hR.fa hy), h4, h5.le⟩
  | l k =>
    intro f E ρ σ τ _ hlc _ hR hg _
    have hk : k < E.length := by simpa [lc] using hlc
    obtain ⟨_, hv⟩ := hR.env k hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := copy_facts (x := rg f) (y := .v (rg (E.getD k 0))) (σ := τ) (L := L) hO
      (hg.1 _)
    exact ⟨h1, h2.trans hv, fun y hy => h3 y (rg_ne hR.fa hy), h4, h5.le⟩
  | get A i ih =>
    intro f E ρ σ τ hgv hlc hd hR hg hok
    obtain ⟨oki, hi0, hiL⟩ := hok
    obtain ⟨s1, v1, f1, a1, t1⟩ := ih f E ρ σ τ hgv hlc hd hR hg oki
    have hg1 := good_exec hO hg s1
    refine ⟨⟨s1, ?_⟩, ?_, fun y hy => ?_, ?_, ?_⟩
    · show 0 ≤ ((comp i f E).exec τ).s (rg f) ∧ ((comp i f E).exec τ).s (rg f) < L ∧
        |((comp i f E).exec τ).s (rg f)| < O
      exact ⟨by rw [v1]; exact hi0, by rw [v1]; exact hiL, hg1.1 _⟩
    · show (setS ((comp i f E).exec τ) (rg f) _).s (rg f) = _
      rw [setS_s_self, Arg.eval_v, v1, a1, hR.arr]; rfl
    · show (setS ((comp i f E).exec τ) (rg f) _).s y = _
      rw [setS_s_ne _ (rg_ne hR.fa hy), f1 y hy]
    · show (setS ((comp i f E).exec τ) (rg f) _).A = _
      rw [setS_A, a1]
    · show (comp i f E).steps L τ + (100 + 12 * L) ≤ _
      simp only [cb]; omega
  | op o e₁ e₂ ih₁ ih₂ =>
    intro f E ρ σ τ hgv hlc hd hR hg hok
    simp only [gv, lc, Bool.and_eq_true] at hgv hlc
    simp only [dep] at hd
    have hp₂ := dep_pos e₂
    obtain ⟨ok₁, ok₂, hf, hdiv⟩ := hok
    have hfa : f < a := hR.fa
    obtain ⟨s1, v1, f1, a1, t1⟩ := ih₁ f E ρ σ τ hgv.1 hlc.1 (by omega) hR hg ok₁
    have hg1 := good_exec hO hg s1
    have hR1 : Rel g (f + 1) E ρ σ ((comp e₁ f E).exec τ) := hR.mono (by omega) (by omega) f1 a1
    obtain ⟨s2, v2, f2, a2, t2⟩ := ih₂ (f + 1) E ρ σ _ hgv.2 hlc.2 (by omega) hR1 hg1 ok₂
    have hg2 := good_exec hO hg1 s2
    set τ1 := (comp e₁ f E).exec τ
    set τ2 := (comp e₂ (f + 1) E).exec τ1
    have w1 : τ2.s (rg f) = e₁.ev ρ σ := by rw [f2 _ (by rw [rg_val hfa]; omega), v1]
    refine ⟨⟨s1, s2, ?_⟩, ?_, fun y hy => ?_, ?_, ?_⟩
    · show |τ2.s (rg f)| < O ∧ |τ2.s (rg (f + 1))| < O ∧ |o.f (τ2.s (rg f)) (τ2.s (rg (f + 1)))| < O ∧
        ((o = .div ∨ o = .mod) → 0 < τ2.s (rg (f + 1)))
      refine ⟨hg2.1 _, hg2.1 _, ?_, ?_⟩
      · rw [w1, v2]; exact hf
      · rw [v2]; exact hdiv
    · show (setS τ2 (rg f) _).s (rg f) = _
      rw [setS_s_self, Arg.eval_v, Arg.eval_v, w1, v2]; rfl
    · show (setS τ2 (rg f) _).s y = _
      rw [setS_s_ne _ (rg_ne hfa hy), f2 y (by omega), f1 y hy]
    · show (setS τ2 (rg f) _).A = _
      rw [setS_A, a2, a1]
    · show (comp e₁ f E).steps L τ + ((comp e₂ (f + 1) E).steps L τ1 + 80) ≤ _
      simp only [cb]; omega
  | ite d e₁ e₂ ihd ih₁ ih₂ =>
    intro f E ρ σ τ hgv hlc hd hR hg hok
    simp only [gv, lc, Bool.and_eq_true] at hgv hlc
    simp only [dep] at hd
    obtain ⟨okd, ok₁, ok₂⟩ := hok
    have hfa : f < a := hR.fa
    obtain ⟨s1, v1, f1, a1, t1⟩ := ihd f E ρ σ τ hgv.1.1 hlc.1.1 (by omega) hR hg okd
    have hg1 := good_exec hO hg s1
    have hR1 : Rel g f E ρ σ ((comp d f E).exec τ) := hR.mono le_rfl hfa f1 a1
    set τ1 := (comp d f E).exec τ
    by_cases hc : d.ev ρ σ ≠ 0
    · obtain ⟨s2, v2, f2, a2, t2⟩ := ih₁ f E ρ σ τ1 hgv.1.2 hlc.1.2 (by omega) hR1 hg1 (ok₁ hc)
      have hc' : (Arg.v (rg f) : Arg a).eval τ1.s ≠ 0 := by rw [Arg.eval_v, v1]; exact hc
      have hex : (HS.ite (.v (rg f)) (comp e₁ f E) (comp e₂ f E)).exec τ1 = (comp e₁ f E).exec τ1 := by
        rw [exec_ite, if_pos hc']
      refine ⟨⟨s1, hg1.1 _, by rw [if_pos hc']; exact s2⟩, ?_, fun y hy => ?_, ?_, ?_⟩
      · show ((HS.ite (.v (rg f)) (comp e₁ f E) (comp e₂ f E)).exec τ1).s (rg f) = _
        rw [hex, v2]; simp only [Ex.ev, if_pos hc]
      · show ((HS.ite (.v (rg f)) (comp e₁ f E) (comp e₂ f E)).exec τ1).s y = _
        rw [hex, f2 y hy, f1 y hy]
      · show ((HS.ite (.v (rg f)) (comp e₁ f E) (comp e₂ f E)).exec τ1).A = _
        rw [hex, a2, a1]
      · show (comp d f E).steps L τ + (30 + if (Arg.v (rg f) : Arg a).eval τ1.s ≠ 0 then
          (comp e₁ f E).steps L τ1 else (comp e₂ f E).steps L τ1) ≤ _
        rw [if_pos hc']; simp only [cb]; have := le_max_left (e₁.cb K L) (e₂.cb K L); omega
    · have hc0 : d.ev ρ σ = 0 := not_not.1 hc
      obtain ⟨s2, v2, f2, a2, t2⟩ := ih₂ f E ρ σ τ1 hgv.2 hlc.2 (by omega) hR1 hg1 (ok₂ hc0)
      have hc' : ¬ (Arg.v (rg f) : Arg a).eval τ1.s ≠ 0 := by rw [Arg.eval_v, v1]; exact hc
      have hex : (HS.ite (.v (rg f)) (comp e₁ f E) (comp e₂ f E)).exec τ1 = (comp e₂ f E).exec τ1 := by
        rw [exec_ite, if_neg hc']
      refine ⟨⟨s1, hg1.1 _, by rw [if_neg hc']; exact s2⟩, ?_, fun y hy => ?_, ?_, ?_⟩
      · show ((HS.ite (.v (rg f)) (comp e₁ f E) (comp e₂ f E)).exec τ1).s (rg f) = _
        rw [hex, v2]; simp only [Ex.ev, if_neg hc]
      · show ((HS.ite (.v (rg f)) (comp e₁ f E) (comp e₂ f E)).exec τ1).s y = _
        rw [hex, f2 y hy, f1 y hy]
      · show ((HS.ite (.v (rg f)) (comp e₁ f E) (comp e₂ f E)).exec τ1).A = _
        rw [hex, a2, a1]
      · show (comp d f E).steps L τ + (30 + if (Arg.v (rg f) : Arg a).eval τ1.s ≠ 0 then
          (comp e₁ f E).steps L τ1 else (comp e₂ f E).steps L τ1) ≤ _
        rw [if_neg hc']; simp only [cb]; have := le_max_right (e₁.cb K L) (e₂.cb K L); omega
  | fold o c₀ n e ihn ihe =>
    intro f E ρ σ τ hgv hlc hd hR hg hok
    simp only [gv, lc, Bool.and_eq_true] at hgv hlc
    simp only [dep] at hd
    have hpn := dep_pos n
    have hpe := dep_pos e
    obtain ⟨okn, hc₀, hNK, oke⟩ := hok
    have hfa : f < a := hR.fa
    obtain ⟨s1, v1, f1, a1, t1⟩ := ihn (f + 1) E ρ σ τ hgv.1 hlc.1 (by omega)
      (hR.mono (by omega) (by omega) (fun _ _ => rfl) rfl) hg okn
    have hg1 := good_exec hO hg s1
    set τ1 := (comp n (f + 1) E).exec τ
    set N := (n.ev ρ σ).toNat with hN
    set F : ℕ → ℤ := fun i => e.ev ((i : ℤ) :: ρ) σ with hF
    have hnO : |n.ev ρ σ| < O := by rw [← v1]; exact hg1.1 _
    have hNO : (N : ℤ) < O := by
      have := le_abs_self (n.ev ρ σ); rw [hN]; omega
    have s2 : (HS.op (rg f) .add (.c c₀) (.c 0) : HS a b).Safe O L τ1 :=
      ⟨hc₀, by simp; omega, by simpa [Op.f] using hc₀, by simp⟩
    have hg2 := good_exec hO hg1 s2
    set τ2 := (HS.op (rg f) .add (.c c₀) (.c 0) : HS a b).exec τ1 with hτ2
    have e2 : ∀ y : Fin a, y ≠ rg f → τ2.s y = τ1.s y := fun y hy => setS_s_ne _ hy _
    have e2f : τ2.s (rg f) = c₀ := by rw [hτ2, exec_op, setS_s_self]; simp [Op.f]
    have e2A : τ2.A = τ1.A := rfl
    let I : ℕ → St a b → Prop := fun j υ => (∀ y : Fin a, y.val < f → υ.s y = τ.s y) ∧ υ.A = τ.A ∧
      υ.s (rg (f + 1)) = n.ev ρ σ ∧ υ.s (rg f) = foldR o c₀ F j ∧ υ.s (rg (f + 2)) = j
    have h0 : ∀ σ' : St a b, Good O L σ' → σ' = τ2 →
        |(Arg.v (rg (f + 1)) : Arg a).eval (setS σ' (rg (f + 2)) 0).s| < O ∧
        ((Arg.v (rg (f + 1)) : Arg a).eval (setS σ' (rg (f + 2)) 0).s).toNat = N ∧ I 0 (setS σ' (rg (f + 2)) 0) := by
      rintro σ' - rfl
      have e1 : (setS τ2 (rg (f + 2)) 0).s (rg (f + 1)) = n.ev ρ σ := by
        rw [setS_s_ne _ (rg_ne' (by omega) (by omega) (by omega)), e2 _ (rg_ne' (by omega) (by omega) (by omega)),
          v1]
      rw [Arg.eval_v, e1]
      refine ⟨hnO, rfl, fun y hy => ?_, by rw [setS_A, e2A, a1], e1, ?_, by simp⟩
      · rw [setS_s_ne _ (rg_ne (by omega) (by omega)), e2 _ (rg_ne hfa hy), f1 y (by omega)]
      · rw [setS_s_ne _ (rg_ne' (by omega) (by omega) (by omega)), e2f]; rfl
    have hb : ∀ j < N, HT O L (I j)
        (.seq (comp e (f + 3) ((f + 2) :: E)) (.op (rg f) o (.v (rg f)) (.v (rg (f + 3)))))
        (fun υ => |υ.s (rg (f + 2)) + 1| < O ∧ I (j + 1) (setS υ (rg (f + 2)) (υ.s (rg (f + 2)) + 1)))
        (e.cb K L + 80) := by
      intro j hj υ hgυ hI
      obtain ⟨if1, ia, in1, iacc, ix⟩ := hI
      obtain ⟨okj, hfj, hdj⟩ := oke j hj
      have hRυ : Rel g (f + 3) ((f + 2) :: E) ((j : ℤ) :: ρ) σ υ :=
        (hR.mono le_rfl hfa (fun y hy => if1 y hy) ia).push (by omega) (by omega) (by omega) ix
      obtain ⟨s3, v3, f3, a3, t3⟩ := ihe (f + 3) ((f + 2) :: E) ((j : ℤ) :: ρ) σ υ hgv.2
        (by simpa using hlc.2) (by omega) hRυ hgυ okj
      have hg3 := good_exec hO hgυ s3
      set υ1 := (comp e (f + 3) ((f + 2) :: E)).exec υ
      have w0 : υ1.s (rg f) = foldR o c₀ F j := by rw [f3 _ (by rw [rg_val hfa]; omega), iacc]
      have w1 : υ1.s (rg (f + 1)) = n.ev ρ σ := by rw [f3 _ (by rw [rg_val (by omega)]; omega), in1]
      have w2 : υ1.s (rg (f + 2)) = j := by rw [f3 _ (by rw [rg_val (by omega)]; omega), ix]
      have hstep : o.f (foldR o c₀ F j) (F j) = foldR o c₀ F (j + 1) := rfl
      have hex : (HS.seq (comp e (f + 3) ((f + 2) :: E)) (.op (rg f) o (.v (rg f)) (.v (rg (f + 3))))).exec υ =
          setS υ1 (rg f) (foldR o c₀ F (j + 1)) := by
        rw [exec_seq, exec_op, Arg.eval_v, Arg.eval_v, w0, v3]; rfl
      have ne02 : (rg (f + 2) : Fin a) ≠ rg f := rg_ne' (by omega) (by omega) (by omega)
      have ne12 : (rg (f + 1) : Fin a) ≠ rg (f + 2) := rg_ne' (by omega) (by omega) (by omega)
      have ne10 : (rg (f + 1) : Fin a) ≠ rg f := rg_ne' (by omega) (by omega) (by omega)
      have ne02' : (rg f : Fin a) ≠ rg (f + 2) := rg_ne' (by omega) (by omega) (by omega)
      refine ⟨⟨s3, ?_⟩, ?_, ?_⟩
      · show |υ1.s (rg f)| < O ∧ |υ1.s (rg (f + 3))| < O ∧ |o.f (υ1.s (rg f)) (υ1.s (rg (f + 3)))| < O ∧
          ((o = .div ∨ o = .mod) → 0 < υ1.s (rg (f + 3)))
        refine ⟨hg3.1 _, hg3.1 _, ?_, ?_⟩
        · rw [w0, v3, hstep]; exact hfj
        · rw [v3]; exact hdj
      · rw [hex]
        beta_reduce
        have x2 : (setS υ1 (rg f) (foldR o c₀ F (j + 1))).s (rg (f + 2)) = j := by
          rw [setS_s_ne _ ne02, w2]
        have hj1 : |((j : ℤ) + 1)| < O := by
          rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]; exact abs_nat_lt' (by omega)
        rw [x2]
        refine ⟨hj1, fun y hy => ?_, by rw [setS_A, setS_A, a3, ia], ?_, ?_, ?_⟩
        · rw [setS_s_ne _ (rg_ne (by omega) (by omega)), setS_s_ne _ (rg_ne hfa hy), f3 y (by omega), if1 y hy]
        · rw [setS_s_ne _ ne12, setS_s_ne _ ne10, w1]
        · rw [setS_s_ne _ ne02', setS_s_self]
        · rw [setS_s_self]; push_cast; rfl
      · show (comp e (f + 3) ((f + 2) :: E)).steps L υ + 80 ≤ _
        omega
    obtain ⟨sL, IL, tL⟩ := HT.loopN (P := fun υ => υ = τ2) (Q := I N) hO (rg (f + 2)) (.v (rg (f + 1))) _ N
      (fun _ => e.cb K L + 80) I h0 hb (fun _ h => h) τ2 hg2 rfl
    obtain ⟨if1, ia, -, iacc, -⟩ := IL
    have hsum := sum_le_mul hNK (fun _ => e.cb K L + 80) (fun _ _ => le_rfl)
    have hK : K * (e.cb K L + 80 + 12) = K * (e.cb K L + 92) := by ring
    refine ⟨⟨s1, s2, sL⟩, iacc, if1, ia, ?_⟩
    show (comp n (f + 1) E).steps L τ + (80 + (HS.loop (rg (f + 2)) (.v (rg (f + 1)))
      (.seq (comp e (f + 3) ((f + 2) :: E)) (.op (rg f) o (.v (rg f)) (.v (rg (f + 3)))))).steps L τ2) ≤ _
    simp only [cb]
    omega
  | iter c₀ n e ihc ihn ihe =>
    intro f E ρ σ τ hgv hlc hd hR hg hok
    simp only [gv, lc, Bool.and_eq_true] at hgv hlc
    simp only [dep] at hd
    have hpn := dep_pos n
    have hpe := dep_pos e
    obtain ⟨okc, okn, hNK, oke⟩ := hok
    have hfa : f < a := hR.fa
    obtain ⟨s1, v1, f1, a1, t1⟩ := ihc f E ρ σ τ hgv.1.1 hlc.1.1 (by omega) hR hg okc
    have hg1 := good_exec hO hg s1
    set τ1 := (comp c₀ f E).exec τ
    obtain ⟨s2, v2, f2, a2, t2⟩ := ihn (f + 1) E ρ σ τ1 hgv.1.2 hlc.1.2 (by omega)
      (hR.mono (by omega) (by omega) (fun y hy => f1 y (by omega)) a1) hg1 okn
    have hg2 := good_exec hO hg1 s2
    set τ2 := (comp n (f + 1) E).exec τ1
    set N := (n.ev ρ σ).toNat with hN
    set G : ℕ → ℤ := iterR (c₀.ev ρ σ) (fun g i => e.ev (g :: (i : ℤ) :: ρ) σ) with hG
    have hnO : |n.ev ρ σ| < O := by rw [← v2]; exact hg2.1 _
    have e2f : τ2.s (rg f) = c₀.ev ρ σ := by rw [f2 _ (by rw [rg_val hfa]; omega), v1]
    let I : ℕ → St a b → Prop := fun j υ => (∀ y : Fin a, y.val < f → υ.s y = τ.s y) ∧ υ.A = τ.A ∧
      υ.s (rg (f + 1)) = n.ev ρ σ ∧ υ.s (rg f) = G j ∧ υ.s (rg (f + 2)) = j
    have h0 : ∀ σ' : St a b, Good O L σ' → σ' = τ2 →
        |(Arg.v (rg (f + 1)) : Arg a).eval (setS σ' (rg (f + 2)) 0).s| < O ∧
        ((Arg.v (rg (f + 1)) : Arg a).eval (setS σ' (rg (f + 2)) 0).s).toNat = N ∧ I 0 (setS σ' (rg (f + 2)) 0) := by
      rintro σ' - rfl
      have e1 : (setS τ2 (rg (f + 2)) 0).s (rg (f + 1)) = n.ev ρ σ := by
        rw [setS_s_ne _ (rg_ne' (by omega) (by omega) (by omega)), v2]
      rw [Arg.eval_v, e1]
      refine ⟨hnO, rfl, fun y hy => ?_, by rw [setS_A, a2, a1], e1, ?_, by simp⟩
      · rw [setS_s_ne _ (rg_ne (by omega) (by omega)), f2 y (by omega), f1 y hy]
      · rw [setS_s_ne _ (rg_ne' (by omega) (by omega) (by omega)), e2f]; rfl
    have hb : ∀ j < N, HT O L (I j)
        (.seq (comp e (f + 3) (f :: (f + 2) :: E)) (.op (rg f) .add (.v (rg (f + 3))) (.c 0)))
        (fun υ => |υ.s (rg (f + 2)) + 1| < O ∧ I (j + 1) (setS υ (rg (f + 2)) (υ.s (rg (f + 2)) + 1)))
        (e.cb K L + 80) := by
      intro j hj υ hgυ hI
      obtain ⟨if1, ia, in1, iacc, ix⟩ := hI
      have hRυ : Rel g (f + 3) (f :: (f + 2) :: E) (G j :: (j : ℤ) :: ρ) σ υ :=
        ((hR.mono le_rfl hfa (fun y hy => if1 y hy) ia).push (by omega) (by omega) (by omega) ix).push le_rfl
          (by omega) (by omega) iacc
      obtain ⟨s3, v3, f3, a3, t3⟩ := ihe (f + 3) (f :: (f + 2) :: E) (G j :: (j : ℤ) :: ρ) σ υ hgv.2
        (by simpa using hlc.2) (by omega) hRυ hgυ (oke j hj)
      have hg3 := good_exec hO hgυ s3
      set υ1 := (comp e (f + 3) (f :: (f + 2) :: E)).exec υ
      have w1 : υ1.s (rg (f + 1)) = n.ev ρ σ := by rw [f3 _ (by rw [rg_val (by omega)]; omega), in1]
      have w2 : υ1.s (rg (f + 2)) = j := by rw [f3 _ (by rw [rg_val (by omega)]; omega), ix]
      have hstep : e.ev (G j :: (j : ℤ) :: ρ) σ = G (j + 1) := rfl
      obtain ⟨c1, c2, c3, c4, c5⟩ := copy_facts (x := rg f) (y := .v (rg (f + 3))) (σ := υ1) (L := L) hO (hg3.1 _)
      have ne02 : (rg (f + 2) : Fin a) ≠ rg f := rg_ne' (by omega) (by omega) (by omega)
      have ne12 : (rg (f + 1) : Fin a) ≠ rg (f + 2) := rg_ne' (by omega) (by omega) (by omega)
      have ne10 : (rg (f + 1) : Fin a) ≠ rg f := rg_ne' (by omega) (by omega) (by omega)
      have ne02' : (rg f : Fin a) ≠ rg (f + 2) := rg_ne' (by omega) (by omega) (by omega)
      set υ2 := (HS.op (rg f) .add (.v (rg (f + 3))) (.c 0) : HS a b).exec υ1
      have x2 : υ2.s (rg (f + 2)) = j := by rw [c3 _ ne02, w2]
      refine ⟨⟨s3, c1⟩, ?_, ?_⟩
      · show |υ2.s (rg (f + 2)) + 1| < O ∧ I (j + 1) (setS υ2 (rg (f + 2)) (υ2.s (rg (f + 2)) + 1))
        have hNO : (N : ℤ) < O := by
          have := le_abs_self (n.ev ρ σ); rw [hN]; omega
        have hj1 : |((j : ℤ) + 1)| < O := by
          rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]; exact abs_nat_lt' (by omega)
        rw [x2]
        refine ⟨hj1, fun y hy => ?_, by rw [setS_A, c4, a3, ia], ?_, ?_, ?_⟩
        · rw [setS_s_ne _ (rg_ne (by omega) (by omega)), c3 _ (rg_ne hfa hy), f3 y (by omega), if1 y hy]
        · rw [setS_s_ne _ ne12, c3 _ ne10, w1]
        · rw [setS_s_ne _ ne02', c2, Arg.eval_v, v3]; rfl
        · rw [setS_s_self]; push_cast; rfl
      · show (comp e (f + 3) (f :: (f + 2) :: E)).steps L υ + 80 ≤ _
        omega
    obtain ⟨sL, IL, tL⟩ := HT.loopN (P := fun υ => υ = τ2) (Q := I N) hO (rg (f + 2)) (.v (rg (f + 1))) _ N
      (fun _ => e.cb K L + 80) I h0 hb (fun _ h => h) τ2 hg2 rfl
    obtain ⟨if1, ia, -, iacc, -⟩ := IL
    have hsum := sum_le_mul hNK (fun _ => e.cb K L + 80) (fun _ _ => le_rfl)
    have hK : K * (e.cb K L + 80 + 12) = K * (e.cb K L + 92) := by ring
    refine ⟨⟨s1, s2, sL⟩, iacc, if1, ia, ?_⟩
    show (comp c₀ f E).steps L τ + ((comp n (f + 1) E).steps L τ1 + (HS.loop (rg (f + 2)) (.v (rg (f + 1)))
      (.seq (comp e (f + 3) (f :: (f + 2) :: E)) (.op (rg f) .add (.v (rg (f + 3))) (.c 0)))).steps L τ2) ≤ _
    simp only [cb]
    omega
  | lett e₁ e₂ ih₁ ih₂ =>
    intro f E ρ σ τ hgv hlc hd hR hg hok
    simp only [gv, lc, Bool.and_eq_true] at hgv hlc
    simp only [dep] at hd
    have hp₂ := dep_pos e₂
    obtain ⟨ok₁, ok₂⟩ := hok
    have hfa : f < a := hR.fa
    obtain ⟨s1, v1, f1, a1, t1⟩ := ih₁ f E ρ σ τ hgv.1 hlc.1 (by omega) hR hg ok₁
    have hg1 := good_exec hO hg s1
    set τ1 := (comp e₁ f E).exec τ
    have hR1 : Rel g (f + 1) (f :: E) (e₁.ev ρ σ :: ρ) σ τ1 :=
      (hR.mono le_rfl hfa f1 a1).push (by omega) (by omega) (by omega) v1
    obtain ⟨s2, v2, f2, a2, t2⟩ := ih₂ (f + 1) (f :: E) (e₁.ev ρ σ :: ρ) σ τ1 hgv.2 (by simpa using hlc.2)
      (by omega) hR1 hg1 ok₂
    have hg2 := good_exec hO hg1 s2
    set τ2 := (comp e₂ (f + 1) (f :: E)).exec τ1
    obtain ⟨c1, c2, c3, c4, c5⟩ := copy_facts (x := rg f) (y := .v (rg (f + 1))) (σ := τ2) (L := L) hO (hg2.1 _)
    refine ⟨⟨s1, s2, c1⟩, ?_, fun y hy => ?_, ?_, ?_⟩
    · show ((HS.op (rg f) .add (.v (rg (f + 1))) (.c 0) : HS a b).exec τ2).s (rg f) = _
      rw [c2, Arg.eval_v, v2]; rfl
    · show ((HS.op (rg f) .add (.v (rg (f + 1))) (.c 0) : HS a b).exec τ2).s y = _
      rw [c3 _ (rg_ne hfa hy), f2 y (by omega), f1 y hy]
    · show ((HS.op (rg f) .add (.v (rg (f + 1))) (.c 0) : HS a b).exec τ2).A = _
      rw [c4, a2, a1]
    · show (comp e₁ f E).steps L τ + ((comp e₂ (f + 1) (f :: E)).steps L τ1 +
        (HS.op (rg f) .add (.v (rg (f + 1))) (.c 0) : HS a b).steps L τ2) ≤ _
      rw [c5]; simp only [cb]; omega

theorem rg_fin (x : Fin a) : (rg x.val : Fin a) = x := Fin.ext (rg_val x.2)

theorem comp_wA (A : Fin b) : ∀ (e : Ex a b) (f : ℕ) (E : List ℕ), (comp e f E).wA A = false := by
  intro e
  induction e with
  | c _ | v _ | l _ => intro f E; rfl
  | get _ i ih => intro f E; simp only [comp, HS.wA, ih, Bool.false_or]
  | op _ e₁ e₂ ih₁ ih₂ => intro f E; simp only [comp, HS.wA, ih₁, ih₂, Bool.or_false]
  | ite d e₁ e₂ ihd ih₁ ih₂ => intro f E; simp only [comp, HS.wA, ihd, ih₁, ih₂, Bool.or_false]
  | fold _ _ n e ihn ihe => intro f E; simp only [comp, HS.wA, ihn, ihe, Bool.or_false]
  | iter c₀ n e ihc ihn ihe => intro f E; simp only [comp, HS.wA, ihc, ihn, ihe, Bool.or_false]
  | lett e₁ e₂ ih₁ ih₂ => intro f E; simp only [comp, HS.wA, ih₁, ih₂, Bool.or_false]

theorem rg_ne_ge {n : ℕ} (h : n < a) {y : Fin a} (hy : y.val < n) : decide ((rg n : Fin a) = y) = false :=
  decide_eq_false (rg_ne h hy).symm

/-- The compiled code writes only variables from `f` on. -/
theorem comp_wS : ∀ (e : Ex a b) (f : ℕ) (E : List ℕ), f + e.dep ≤ a → ∀ y : Fin a, y.val < f →
    (comp e f E).wS y = false := by
  intro e
  induction e with
  | c _ | v _ | l _ =>
    intro f E hd y hy; simp only [Ex.dep] at hd; exact rg_ne_ge (by omega) hy
  | get _ i ih =>
    intro f E hd y hy; simp only [Ex.dep] at hd
    simp only [comp, HS.wS, ih f E hd y hy, rg_ne_ge (by have := i.dep_pos; omega) hy, Bool.or_false]
  | op _ e₁ e₂ ih₁ ih₂ =>
    intro f E hd y hy; simp only [Ex.dep] at hd; have := e₂.dep_pos
    simp only [comp, HS.wS, ih₁ f E (by omega) y hy, ih₂ (f + 1) E (by omega) y (by omega),
      rg_ne_ge (by omega) hy, Bool.or_false]
  | ite d e₁ e₂ ihd ih₁ ih₂ =>
    intro f E hd y hy; simp only [Ex.dep] at hd
    simp only [comp, HS.wS, ihd f E (by omega) y hy, ih₁ f E (by omega) y hy, ih₂ f E (by omega) y hy, Bool.or_false]
  | fold _ _ n e ihn ihe =>
    intro f E hd y hy; simp only [Ex.dep] at hd; have := e.dep_pos
    simp only [comp, HS.wS, ihn (f + 1) E (by omega) y (by omega), ihe (f + 3) _ (by omega) y (by omega),
      rg_ne_ge (by omega) hy, rg_ne_ge (show f + 2 < a by omega) (show y.val < f + 2 by omega), Bool.or_false]
  | iter c₀ n e ihc ihn ihe =>
    intro f E hd y hy; simp only [Ex.dep] at hd; have := e.dep_pos
    simp only [comp, HS.wS, ihc f E (by omega) y hy, ihn (f + 1) E (by omega) y (by omega),
      ihe (f + 3) _ (by omega) y (by omega), rg_ne_ge (by omega) hy,
      rg_ne_ge (show f + 2 < a by omega) (show y.val < f + 2 by omega), Bool.or_false]
  | lett e₁ e₂ ih₁ ih₂ =>
    intro f E hd y hy; simp only [Ex.dep] at hd; have := e₂.dep_pos
    simp only [comp, HS.wS, ih₁ f E (by omega) y hy, ih₂ (f + 1) _ (by omega) y (by omega), rg_ne_ge (by omega) hy,
      Bool.or_false]

/-! ### Statements -/

/-- `x := e` (temporaries from `f` on). -/
def asgP (x : Fin a) (f : ℕ) (e : Ex a b) : HS a b := .seq (comp e f []) (.op x .add (.v (rg f)) (.c 0))

/-- **Assignments.** `R` survives changes of `x`, of the variables from `f` on, and nothing else. -/
theorem asg_HT (hO : 1 ≤ O) (g K f : ℕ) (x : Fin a) (e : Ex a b) (P R : St a b → Prop) (v : ℤ)
    (hgv : e.gv g = true) (hlc : e.lc 0 = true) (hgf : g ≤ f) (hdep : f + e.dep ≤ a)
    (hP : ∀ σ, P σ → e.Ok O L K [] σ ∧ e.ev [] σ = v ∧ R σ)
    (hR : ∀ σ τ, R σ → (∀ y : Fin a, y.val < f → y ≠ x → τ.s y = σ.s y) → τ.A = σ.A → R τ) :
    HT O L P (asgP x f e) (fun τ => R τ ∧ τ.s x = v) (e.cb K L + 80) := by
  intro σ hg hp
  obtain ⟨hok, hv, hRσ⟩ := hP σ hp
  have hfa : f < a := by have := e.dep_pos; omega
  have hRel : Rel g f [] [] σ σ := ⟨hgf, hfa, fun _ _ => rfl, rfl, rfl, fun k hk => absurd hk (by simp)⟩
  obtain ⟨s1, v1, f1, a1, t1⟩ := comp_ok hO g K e f [] [] σ σ hgv hlc hdep hRel hg hok
  have hg1 := good_exec hO hg s1
  obtain ⟨c1, c2, c3, c4, c5⟩ := copy_facts (x := x) (y := .v (rg f)) (σ := (comp e f []).exec σ) (L := L) hO
    (hg1.1 _)
  refine ⟨⟨s1, c1⟩, ⟨hR σ _ hRσ (fun y hy hyx => ?_) ?_, ?_⟩, ?_⟩
  · show ((HS.op x .add (.v (rg f)) (.c 0)).exec ((comp e f []).exec σ)).s y = σ.s y
    rw [c3 y hyx, f1 y hy]
  · show ((HS.op x .add (.v (rg f)) (.c 0)).exec ((comp e f []).exec σ)).A = σ.A
    rw [c4, a1]
  · show ((HS.op x .add (.v (rg f)) (.c 0)).exec ((comp e f []).exec σ)).s x = v
    rw [c2, Arg.eval_v, v1, hv]
  · show (comp e f []).steps L σ + (HS.op x .add (.v (rg f)) (.c 0)).steps L ((comp e f []).exec σ) ≤ _
    rw [c5]; omega

/-- `for x < n: A[x] := e` (local `0` the index `x`). -/
def tabP (x n : Fin a) (A : Fin b) (f : ℕ) (e : Ex a b) : HS a b :=
  .loop x (.v n) (.seq (comp e f [x.val]) (.put A (.v x) (.v (rg f))))

/-- **Tables**, whose entries may read the earlier entries. `Inv` survives changes of `x`, of the variables from
`f` on and of the array `A`. -/
theorem tab_HT (hO : 1 ≤ O) (g K f : ℕ) (x n : Fin a) (A : Fin b) (e : Ex a b) (N : ℕ) (F : ℕ → ℤ)
    (Inv : St a b → Prop) (hgv : e.gv g = true) (hlc : e.lc 1 = true) (hgf : g ≤ f) (hxf : x.val < f)
    (hnx : n ≠ x) (hdep : f + e.dep ≤ a) (hN : ∀ τ, Inv τ → τ.s n = N) (hNO : N < O) (hNL : N ≤ L)
    (hInv : ∀ σ τ, Inv σ → (∀ y : Fin a, y.val < f → y ≠ x → τ.s y = σ.s y) → (∀ B, B ≠ A → τ.A B = σ.A B) →
      Inv τ)
    (hb : ∀ j < N, ∀ σ, Inv σ → σ.s x = j → (∀ i < j, σ.A A i = F i) →
      e.Ok O L K [(j : ℤ)] σ ∧ e.ev [(j : ℤ)] σ = F j) :
    HT O L Inv (tabP x n A f e) (fun τ => Inv τ ∧ ∀ j < N, τ.A A j = F j)
      (20 + N * (e.cb K L + 160 + 12 * L + 12)) := by
  have hfa : f < a := by have := e.dep_pos; omega
  refine HT.loop hO x (.v n) _ N _ (fun j τ => Inv τ ∧ τ.s x = j ∧ ∀ i < j, τ.A A i = F i)
    (fun σ _ hI => ?_) (fun j hj => ?_) (fun τ h => ⟨h.1, h.2.2⟩)
  · have h1 : (setS σ x 0).s n = N := by rw [setS_s_ne _ hnx]; exact hN σ hI
    rw [Arg.eval_v, h1]
    exact ⟨abs_nat_lt' hNO, by simp, hInv σ _ hI (fun y _ hy => setS_s_ne _ hy _) (fun _ _ => rfl), by simp,
      fun i hi => absurd hi (by omega)⟩
  · intro σ hg hI
    obtain ⟨hI, hx, hA⟩ := hI
    obtain ⟨hok, hv⟩ := hb j hj σ hI hx hA
    have hRel : Rel g f [x.val] [(j : ℤ)] σ σ := ⟨hgf, hfa, fun _ _ => rfl, rfl, rfl, fun k hk => by
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      exact ⟨hxf, by simp [rg_fin, hx]⟩⟩
    obtain ⟨s1, v1, f1, a1, t1⟩ := comp_ok hO g K e f [x.val] [(j : ℤ)] σ σ hgv hlc hdep hRel hg hok
    have hg1 := good_exec hO hg s1
    set σ1 := (comp e f [x.val]).exec σ
    have w1 : σ1.s x = j := by rw [f1 x hxf, hx]
    have hjO : |((j : ℤ) + 1)| < O := by
      rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]; exact abs_nat_lt' (by omega)
    refine ⟨⟨s1, ?_⟩, ?_, ?_⟩
    · show 0 ≤ σ1.s x ∧ σ1.s x < L ∧ |σ1.s x| < O ∧ |σ1.s (rg f)| < O
      rw [w1]
      exact ⟨by positivity, by exact_mod_cast (show j < L by omega), abs_nat_lt' (by omega), hg1.1 _⟩
    · have hex : ((comp e f [x.val]).seq (HS.put A (Arg.v x) (Arg.v (rg f)))).exec σ = setA σ1 A j (F j) := by
        show setA σ1 A ((Arg.v x).eval σ1.s).toNat ((Arg.v (rg f)).eval σ1.s) = _
        rw [Arg.eval_v, Arg.eval_v, w1, v1, hv, Int.toNat_natCast]
      rw [hex]
      beta_reduce
      rw [setA_s, w1]
      refine ⟨hjO, hInv σ _ hI (fun y hy hyx => ?_) (fun B hB => ?_), by simp, fun i hi => ?_⟩
      · rw [setS_s_ne _ hyx, setA_s, f1 y hy]
      · funext u; rw [setS_A, setA_A, if_neg (fun h => hB h.1), a1]
      · rw [setS_A, setA_A]
        by_cases hij : i = j
        · rw [if_pos ⟨rfl, hij⟩, hij]
        · rw [if_neg (fun h => hij h.2), a1]; exact hA i (by omega)
    · show (comp e f [x.val]).steps L σ + (160 + 12 * L) ≤ _
      omega

omit [NeZero a] in
/-- **Sums with bounded terms**: `acc := Σ_{j < N} F j`, where the body computes `r = F j` and bounds it by `M`. -/
theorem sumL_HT (hO1 : 1 ≤ O) (acc x xn r : Fin a) (body : HS a b) (N S : ℕ) (F : ℕ → ℤ) (M : ℤ)
    (Inv : St a b → Prop) (hxn : xn ≠ x) (hax : acc ≠ x) (hxna : xn ≠ acc) (hra : r ≠ acc)
    (hN : ∀ τ, Inv τ → τ.s xn = N) (hNO : N < O) (hM : 0 ≤ M) (hNM : (N : ℤ) * M < O)
    (hwx : body.wS x = false) (hwa : body.wS acc = false)
    (hIx : ∀ τ v, Inv τ → Inv (setS τ x v)) (hIa : ∀ τ v, Inv τ → Inv (setS τ acc v))
    (hb : ∀ j < N, HT O L (fun τ => Inv τ ∧ τ.s x = j) body (fun τ => Inv τ ∧ τ.s r = F j ∧ |F j| ≤ M) S) :
    HT O L Inv (foldL .add 0 acc x xn r body) (fun τ => Inv τ ∧ τ.s acc = ∑ j ∈ range N, F j)
      (100 + N * (S + 92)) := by
  have h0 : HT O L Inv (.op acc .add (.c 0) (.c 0) : HS a b)
      (fun τ => Inv τ ∧ τ.s acc = ∑ j ∈ range 0, F j ∧ |∑ j ∈ range 0, F j| ≤ (0 : ℕ) * M) 80 :=
    HT.op acc .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega)) fun σ _ hI => by
      simp only [Arg.eval_c, Op.f, add_zero]
      exact ⟨by simp; omega, by decide, hIa σ _ hI, by simp, by simp⟩
  have hl : HT O L (fun τ => Inv τ ∧ τ.s acc = ∑ j ∈ range 0, F j ∧ |∑ j ∈ range 0, F j| ≤ (0 : ℕ) * M)
      (.loop x (.v xn) (.seq body (.op acc .add (.v acc) (.v r))))
      (fun τ => Inv τ ∧ τ.s acc = ∑ j ∈ range N, F j) (20 + N * (S + 80 + 12)) := by
    refine HT.loop hO1 x (.v xn) _ N _ (fun j τ => Inv τ ∧ τ.s x = j ∧ τ.s acc = ∑ i ∈ range j, F i ∧
      |∑ i ∈ range j, F i| ≤ (j : ℕ) * M)
      (fun σ _ ⟨hI, ha, hb0⟩ => ?_) (fun j hj => ?_) (fun τ h => ⟨h.1, h.2.2.1⟩)
    · simp only [Arg.eval_v, setS_s_apply, if_neg hxn, hN σ hI]
      exact ⟨abs_nat_lt' hNO, by simp, hIx σ 0 hI, by simp, by simp only [setS_s_apply, if_neg hax]; exact ha,
        hb0⟩
    · have h1 := (hb j hj).frame (R := fun τ => τ.s x = j ∧ τ.s acc = ∑ i ∈ range j, F i ∧
          |∑ i ∈ range j, F i| ≤ (j : ℕ) * M)
        (fun σ hσ => ⟨(exec_s_frame x body σ hwx).trans hσ.1, (exec_s_frame acc body σ hwa).trans hσ.2.1, hσ.2.2⟩)
      have hstep : |∑ i ∈ range (j + 1), F i| ≤ ((j + 1 : ℕ) : ℤ) * M → |∑ i ∈ range (j + 1), F i| < O :=
        fun h => lt_of_le_of_lt h (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hM) hNM)
      have h2 : HT O L (fun τ => (Inv τ ∧ τ.s r = F j ∧ |F j| ≤ M) ∧ τ.s x = j ∧ τ.s acc = ∑ i ∈ range j, F i ∧
          |∑ i ∈ range j, F i| ≤ (j : ℕ) * M) (.op acc .add (.v acc) (.v r))
          (fun τ => |τ.s x + 1| < O ∧ (Inv (setS τ x (τ.s x + 1)) ∧ (setS τ x (τ.s x + 1)).s x = j + 1 ∧
            (setS τ x (τ.s x + 1)).s acc = ∑ i ∈ range (j + 1), F i ∧
            |∑ i ∈ range (j + 1), F i| ≤ ((j + 1 : ℕ) : ℤ) * M)) 80 :=
        HT.op acc .add trivial trivial fun σ _ ⟨⟨hI, hr, hFM⟩, hx, ha, hab⟩ => by
          simp only [Arg.eval_v, ha, hr, Op.f]
          have hb1 : |∑ i ∈ range (j + 1), F i| ≤ ((j + 1 : ℕ) : ℤ) * M := by
            rw [sum_range_succ]; push_cast
            exact (abs_add_le _ _).trans (by linarith)
          refine ⟨by rw [← sum_range_succ]; exact hstep hb1, fun h => absurd h (by decide), ?_, ?_⟩
          · rw [setS_s_apply, if_neg (Ne.symm hax), hx, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]
            exact abs_nat_lt' (by omega)
          · refine ⟨hIx _ _ (hIa σ _ hI), ?_, ?_, hb1⟩
            · simp only [setS_s_apply, if_pos rfl, if_neg (Ne.symm hax), hx]; push_cast; ring
            · rw [setS_s_apply, if_neg hax, setS_s_apply, if_pos rfl, sum_range_succ]
      exact (HT.seq hO1 (h1.pre fun τ h => ⟨⟨h.1, h.2.1⟩, h.2.1, h.2.2⟩) h2).weaken (by omega)
  exact (HT.seq hO1 h0 hl).weaken (by nlinarith)

theorem asgP_wS {x y : Fin a} {f : ℕ} {e : Ex a b} (hd : f + e.dep ≤ a) (hy : y.val < f) (hxy : x ≠ y) :
    (asgP x f e).wS y = false := by
  simp only [asgP, HS.wS, comp_wS e f [] hd y hy, Bool.false_or, decide_eq_false_iff_not]; exact hxy

theorem asgP_wA (x : Fin a) (f : ℕ) (e : Ex a b) (B : Fin b) : (asgP x f e).wA B = false := by
  simp only [asgP, HS.wA, comp_wA, Bool.or_false]

theorem tabP_wS {x n y : Fin a} {A : Fin b} {f : ℕ} {e : Ex a b} (hd : f + e.dep ≤ a) (hy : y.val < f)
    (hxy : x ≠ y) : (tabP x n A f e).wS y = false := by
  simp only [tabP, HS.wS, comp_wS e f _ hd y hy, Bool.or_false, decide_eq_false_iff_not]; exact hxy

theorem tabP_wA {x n : Fin a} {A B : Fin b} {f : ℕ} {e : Ex a b} (hAB : A ≠ B) : (tabP x n A f e).wA B = false := by
  simp only [tabP, HS.wA, comp_wA, Bool.false_or, decide_eq_false_iff_not]; exact hAB

end Comp

end HL

end RM

end RegularSampling
