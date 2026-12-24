/-
  M5, layer LN: random LOOP programs. `RS` adds fair coins, conditionals and while loops (tests `c ≠ 0` for a LOOP
  expression `c`) to deterministic LOOP blocks. `RS.den k p σ` is the meaning of a program as a `Rand` program over
  the variables, in which every compiled operation declares its N-level cost as `work c 0`.

  `RS.ref`: the compiled program (`RS.code`), started from the clean state `put ρ 0 σ` (variables `σ`, every other
  register zero), refines `RS.den k p σ`: its law is that of the denotation pushed forward by `put ρ 0`, and its cost
  is at most the denotation's cost. All further reasoning about random programs then happens on `Rand` programs over
  `Fin a → ℕ`, with the calculus of `Prob/`.
-/
import RegularSampling.Machine.RM.NLoop

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-! ### Refinement of `Rand` programs, with additive cost slack -/

/-- `p` refines `q` through `F` with cost slack `c`: the law of `p` is the law of `q` pushed forward by `F`, and the
cost of `p` is at most `c` plus the cost of `q`. -/
def RefC {α β : Type} (p : Rand α) (q : Rand β) (F : β → α) (c : ℝ≥0∞) (e : ℕ) : Prop :=
  (∀ G : α → ℝ≥0∞, ∑' a, p.dist a * G a = ∑' b, q.dist b * G (F b)) ∧ p.cost 0 ≤ c + q.cost e

/-- Refinement without slack. -/
abbrev Ref {α β : Type} (p : Rand α) (q : Rand β) (F : β → α) (e : ℕ) : Prop := RefC p q F 0 e

namespace RefC

variable {α β γ δ : Type} {e : ℕ}

theorem mono {p : Rand α} {q : Rand β} {F : β → α} {c c' : ℝ≥0∞} (h : RefC p q F c e) (hc : c ≤ c') :
    RefC p q F c' e := ⟨h.1, h.2.trans (add_le_add hc le_rfl)⟩

theorem supp {p : Rand α} {q : Rand β} {F : β → α} {c : ℝ≥0∞} (h : RefC p q F c e) {a : α} (ha : p.dist a ≠ 0) :
    ∃ b, q.dist b ≠ 0 ∧ a = F b := by
  classical
  have e1 := h.1 (fun y => if y = a then 1 else 0)
  rw [tsum_eq_single a (fun y hy => by simp [hy]), if_pos rfl, mul_one] at e1
  rw [e1] at ha
  obtain ⟨b, hb⟩ : ∃ b, q.dist b * (if F b = a then 1 else 0) ≠ 0 :=
    not_forall.mp (fun hn => ha (ENNReal.tsum_eq_zero.mpr hn))
  by_cases hFb : F b = a
  · rw [if_pos hFb, mul_one] at hb; exact ⟨b, hb, hFb.symm⟩
  · rw [if_neg hFb, mul_zero] at hb; exact absurd rfl hb

/-- **Sequencing.** -/
theorem bind {p : Rand α} {q : Rand β} {F : β → α} {c : ℝ≥0∞} (h : RefC p q F c e) {k₁ : α → Rand γ}
    {k₂ : β → Rand δ} {F' : δ → γ} {c' : ℝ≥0∞} (hk : ∀ b, q.dist b ≠ 0 → RefC (k₁ (F b)) (k₂ b) F' c' e) :
    RefC (Rand.bind p k₁) (Rand.bind q k₂) F' (c + c') e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [tsum_bind, tsum_bind, h.1 (fun a => ∑' y, (k₁ a).dist y * G y)]
    exact tsum_congr_supp _ _ _ fun b hb => (hk b hb).1 G
  · rw [cost_bind, cost_bind, h.1 (fun a => (k₁ a).cost 0)]
    calc p.cost 0 + ∑' b, q.dist b * (k₁ (F b)).cost 0
        ≤ (c + q.cost e) + ∑' b, q.dist b * (c' + (k₂ b).cost e) :=
          add_le_add h.2 (tsum_le_supp _ _ _ fun b hb => (hk b hb).2)
      _ = (c + q.cost e) + (∑' b, q.dist b * c' + ∑' b, q.dist b * (k₂ b).cost e) := by
          rw [← ENNReal.tsum_add]; congr 1; exact tsum_congr fun b => by ring
      _ ≤ (c + q.cost e) + (c' + ∑' b, q.dist b * (k₂ b).cost e) := by
          gcongr
          rw [ENNReal.tsum_mul_right]
          calc (∑' b, q.dist b) * c' ≤ 1 * c' := by
                gcongr; have := Sim.mass_le q; simpa using this
            _ = c' := one_mul _
      _ = c + c' + (q.cost e + ∑' b, q.dist b * (k₂ b).cost e) := by ring

/-- A deterministic step: a program that reaches `F b` with cost at most `c` refines `pure b`. -/
theorem pt {p : Rand α} {b : β} {F : β → α} {c : ℝ≥0∞} (hpt : IsPt p (F b)) (hc : p.cost 0 ≤ c) :
    RefC p (Rand.pure b) F c e := by
  refine ⟨fun G => by rw [hpt G, tsum_rpure], ?_⟩
  rw [cost_pure, add_zero]; exact hc

/-- A declared work on the refined side absorbs the slack. -/
theorem work {p : Rand α} {q : Unit → Rand β} {F : β → α} {c : ℝ≥0∞} {w : ℕ} (h : RefC p (q ()) F c e)
    (hw : c ≤ w) : Ref p (Rand.bind (Rand.work w 0) q) F e := by
  refine ⟨fun G => by rw [h.1 G, tsum_work], ?_⟩
  rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, zero_add]
  simp only [zero_add, one_pow, mul_one]
  exact h.2.trans (add_le_add hw le_rfl)

/-- A declared work on the refining side adds to the slack. -/
theorem work_left {p : Unit → Rand α} {q : Rand β} {F : β → α} {c : ℝ≥0∞} {w : ℕ} (h : RefC (p ()) q F c e) :
    RefC (Rand.bind (Rand.work w 0) p) q F (w + c) e := by
  refine ⟨fun G => by rw [tsum_work, h.1 G], ?_⟩
  rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul]
  simp only [zero_add, one_pow, mul_one]
  calc ((w : ℕ) : ℝ≥0∞) + (p ()).cost 0 ≤ w + (c + q.cost e) := add_le_add le_rfl h.2
    _ = _ := by ring

/-- Mapping both sides. -/
theorem map {p : Rand α} {q : Rand β} {F : β → α} {c : ℝ≥0∞} (h : RefC p q F c e) {f : α → γ} {g : β → δ}
    {F' : δ → γ} (hF : ∀ b, f (F b) = F' (g b)) : RefC (Rand.map f p) (Rand.map g q) F' c e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [tsum_rmap, tsum_rmap, h.1 (fun a => G (f a))]
    exact tsum_congr fun b => by rw [hF]
  · simp only [Rand.map, cost_bind, cost_pure, mul_zero, tsum_zero, add_zero]
    exact h.2

/-- The two sides of a fair coin. -/
theorem coin {k₁ : Bool → Rand α} {k₂ : Bool → Rand β} {F : β → α} {c : ℝ≥0∞}
    (h : ∀ b, RefC (k₁ b) (k₂ b) F c e) : RefC (Rand.bind Rand.coin k₁) (Rand.bind Rand.coin k₂) F c e := by
  refine ⟨fun G => by rw [tsum_coin, tsum_coin, (h false).1, (h true).1], ?_⟩
  rw [cost_bind, cost_bind, cost_coin, cost_coin, tsum_fintype, tsum_fintype, Fintype.sum_bool, Fintype.sum_bool,
    dist_coin, dist_coin]
  calc 1 + (2⁻¹ * (k₁ true).cost 0 + 2⁻¹ * (k₁ false).cost 0)
      ≤ 1 + (2⁻¹ * (c + (k₂ true).cost e) + 2⁻¹ * (c + (k₂ false).cost e)) := by
        gcongr
        · exact (h true).2
        · exact (h false).2
    _ = c + (1 + (2⁻¹ * (k₂ true).cost e + 2⁻¹ * (k₂ false).cost e)) := by
        rw [mul_add, mul_add]
        have : (2⁻¹ : ℝ≥0∞) * c + 2⁻¹ * c = c := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
        calc 1 + (2⁻¹ * c + 2⁻¹ * (k₂ true).cost e + (2⁻¹ * c + 2⁻¹ * (k₂ false).cost e))
            = 1 + ((2⁻¹ * c + 2⁻¹ * c) + (2⁻¹ * (k₂ true).cost e + 2⁻¹ * (k₂ false).cost e)) := by ring
          _ = _ := by rw [this]; ring

end RefC

namespace Ref

variable {α β γ δ : Type} {e : ℕ}

/-- **Iterations**, through an injective state map. -/
theorem iter {f : α → Rand (α ⊕ γ)} {g : β → Rand (β ⊕ δ)} {F : β → α} {F' : δ → γ} (fi : α → β)
    (hfi : ∀ b, fi (F b) = b) (fi' : γ → δ) (hfi' : ∀ d, fi' (F' d) = d)
    (h : ∀ b, Ref (f (F b)) (g b) (Sum.map F F') e) (b₀ : β) : Ref (Rand.iter (F b₀) f) (Rand.iter b₀ g) F' e := by
  set Dc : α → α ⊕ γ → ℝ≥0∞ := fun s z => (f s).dist z with hDc
  set Da : β → β ⊕ δ → ℝ≥0∞ := fun t z => (g t).dist z with hDa
  let Inv : α → Prop := fun a => ∃ b, a = F b
  have hsim : ∀ x, Inv x → ∀ H : β ⊕ δ → ℝ≥0∞,
      ∑' z, Dc x z * H (Sum.map fi fi' z) = ∑' w, Da (fi x) w * H w := by
    rintro x ⟨b, rfl⟩ H
    simp only [hDc, hDa, hfi]
    rw [(h b).1 (fun z => H (Sum.map fi fi' z))]
    refine tsum_congr fun w => ?_
    rcases w with w | w <;> simp [hfi, hfi']
  have hinv : ∀ x, Inv x → ∀ x', Dc x (.inl x') ≠ 0 → Inv x' := by
    rintro x ⟨b, rfl⟩ x' hx'
    obtain ⟨w, -, hw⟩ := RefC.supp (h b) hx'
    rcases w with w | w
    · exact ⟨w, by simpa using hw⟩
    · simp at hw
  have hsupp := iterLim_supp Dc Inv (fun y => ∃ d, y = F' d) (by
    rintro x ⟨b, rfl⟩ z hz
    obtain ⟨w, -, hw⟩ := RefC.supp (h b) hz
    subst hw
    rcases w with w | w
    · exact ⟨w, rfl⟩
    · exact ⟨w, rfl⟩) (F b₀) ⟨b₀, rfl⟩
  have e1 : ∀ a, (Rand.iter (F b₀) f).dist a = iterLim Dc (F b₀) a := fun a => dist_iter (F b₀) f a
  have e2 : ∀ d, (Rand.iter b₀ g).dist d = iterLim Da b₀ d := fun d => dist_iter b₀ g d
  refine ⟨fun G => ?_, ?_⟩
  · have key := iterLim_sim Dc Da fi fi' Inv hsim hinv (F b₀) ⟨b₀, rfl⟩ (fun d => G (F' d))
    rw [hfi] at key
    calc ∑' a, (Rand.iter (F b₀) f).dist a * G a
        = ∑' a, iterLim Dc (F b₀) a * G (F' (fi' a)) := by
          refine tsum_congr fun a => ?_
          rw [e1 a]
          by_cases ha : iterLim Dc (F b₀) a = 0
          · simp [ha]
          · obtain ⟨d, rfl⟩ := hsupp a ha
            rw [hfi']
      _ = ∑' d, iterLim Da b₀ d * G (F' d) := key
      _ = ∑' d, (Rand.iter b₀ g).dist d * G (F' d) := tsum_congr fun d => by rw [e2 d]
  · have c1 : (Rand.iter (F b₀) f).cost 0 = iterCostLim Dc (fun s => (f s).cost 0) (F b₀) := by
      unfold iterCostLim; exact cost_iter 0 (F b₀) f
    have c2 : (Rand.iter b₀ g).cost e = iterCostLim Da (fun t => (g t).cost e) b₀ := by
      unfold iterCostLim; exact cost_iter e b₀ g
    rw [c1, c2, zero_add]
    have := iterCostLim_sim Dc Da fi fi' Inv (fun s => (f s).cost 0) (fun t => (g t).cost e)
      (by rintro x ⟨b, rfl⟩; rw [hfi]; simpa using (h b).2) hsim hinv (F b₀) ⟨b₀, rfl⟩
    rwa [hfi] at this

end Ref

namespace RefC

variable {α β γ : Type} {e : ℕ}

/-- A deterministic prefix. -/
theorem pt_bind {p : Rand γ} {x : γ} (hpt : IsPt p x) {c₁ : ℝ≥0∞} (hc : p.cost 0 ≤ c₁) {k : γ → Rand α}
    {q : Rand β} {F : β → α} {c₂ : ℝ≥0∞} (h : RefC (k x) q F c₂ e) : RefC (Rand.bind p k) q F (c₁ + c₂) e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [tsum_bind, hpt (fun y => ∑' a, (k y).dist a * G a), h.1 G]
  · rw [cost_bind, hpt (fun y => (k y).cost 0)]
    calc p.cost 0 + (k x).cost 0 ≤ c₁ + (c₂ + q.cost e) := add_le_add hc h.2
      _ = _ := by ring

/-- Matching declared works. -/
theorem work2 {p : Unit → Rand α} {q : Unit → Rand β} {F : β → α} {c : ℝ≥0∞} {w₁ w₂ : ℕ}
    (h : RefC (p ()) (q ()) F c e) (hw : (w₁ : ℝ≥0∞) + c ≤ w₂) :
    Ref (Rand.bind (Rand.work w₁ 0) p) (Rand.bind (Rand.work w₂ 0) q) F e :=
  RefC.work (RefC.work_left h) hw

end RefC

/-! ### Bit bounds of LOOP programs -/

namespace LE

variable {a : ℕ}

/-- The largest bit size of a constant or intermediate value. -/
def mb (σ : Fin a → ℕ) : LE a → ℕ
  | var _ => 0
  | const c => Nat.size c
  | bin o x y => max (max (x.mb σ) (y.mb σ)) (Nat.size (o.f (x.eval σ) (y.eval σ)))

theorem bnd_of_mb {σ : Fin a → ℕ} {B : ℕ} : ∀ e : LE a, e.mb σ ≤ B → e.Bnd σ B
  | var _, _ => trivial
  | const _, h => h
  | bin _ x y, h => by
    simp only [mb, max_le_iff] at h
    exact ⟨bnd_of_mb x h.1.1, bnd_of_mb y h.1.2, h.2⟩

end LE

namespace LS

variable {a : ℕ}

/-- The largest bit size of a constant or value computed. -/
def mb : LS a → (Fin a → ℕ) → ℕ
  | skip, _ => 0
  | assign _ e, σ => e.mb σ
  | seq s₁ s₂, σ => max (s₁.mb σ) (s₂.mb (s₁.exec σ))
  | ite c s₁ s₂, σ => max (c.mb σ) (if c.eval σ ≠ 0 then s₁.mb σ else s₂.mb σ)
  | rep n s, σ => max (n.mb σ) ((Finset.range (n.eval σ)).sup fun i => s.mb ((s.exec)^[i] σ))

theorem bnd_of_mb {B : ℕ} : ∀ (s : LS a) (σ : Fin a → ℕ), s.mb σ ≤ B → s.Bnd B σ
  | skip, _, _ => trivial
  | assign _ e, σ, h => LE.bnd_of_mb e h
  | seq s₁ s₂, σ, h => by
    simp only [mb, max_le_iff] at h
    exact ⟨bnd_of_mb s₁ σ h.1, bnd_of_mb s₂ _ h.2⟩
  | ite c s₁ s₂, σ, h => by
    simp only [mb, max_le_iff] at h
    refine ⟨LE.bnd_of_mb c h.1, ?_⟩
    have h2 := h.2
    split_ifs at h2 ⊢
    · exact bnd_of_mb s₁ σ h2
    · exact bnd_of_mb s₂ σ h2
  | rep n s, σ, h => by
    simp only [mb, max_le_iff, Finset.sup_le_iff, Finset.mem_range] at h
    exact ⟨LE.bnd_of_mb n h.1, fun i hi => bnd_of_mb s _ (h.2 i hi)⟩

end LS

/-! ### Random LOOP programs -/

/-- Random LOOP programs over `a` variables. -/
inductive RS (a : ℕ) : Type
  | det (s : LS a)
  | coin (i : Fin a)
  | seq (p q : RS a)
  | ite (c : LE a) (p q : RS a)
  | loop (c : LE a) (p : RS a)

namespace RS

variable {a : ℕ}

/-- The number of scratch registers used. -/
def depth : RS a → ℕ
  | det s => s.depth
  | coin _ => 0
  | seq p q => max p.depth q.depth
  | ite c p q => max c.depth (max p.depth q.depth)
  | loop c p => max c.depth p.depth

end RS

/-- The bit bound used for evaluating `c` at `σ`, with ambient bound `b₀` (the bits of registers outside the
program's variables). -/
def bitsE {a : ℕ} (b₀ : ℕ) (c : LE a) (σ : Fin a → ℕ) : ℕ := max b₀ (max 1 (max (msz σ) (c.mb σ)))

/-- The bit bound used for running `s` at `σ`, with ambient bound `b₀`. -/
def bitsS {a : ℕ} (b₀ : ℕ) (s : LS a) (σ : Fin a → ℕ) : ℕ := max b₀ (max 1 (max (msz σ) (s.mb σ)))

theorem bitsE_one {a b₀ : ℕ} (c : LE a) (σ : Fin a → ℕ) : 1 ≤ bitsE b₀ c σ :=
  le_max_of_le_right (le_max_left _ _)
theorem bitsE_msz {a b₀ : ℕ} (c : LE a) (σ : Fin a → ℕ) : msz σ ≤ bitsE b₀ c σ :=
  le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
theorem bitsE_mb {a b₀ : ℕ} (c : LE a) (σ : Fin a → ℕ) : c.mb σ ≤ bitsE b₀ c σ :=
  le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
theorem bitsS_one {a b₀ : ℕ} (s : LS a) (σ : Fin a → ℕ) : 1 ≤ bitsS b₀ s σ :=
  le_max_of_le_right (le_max_left _ _)
theorem bitsS_msz {a b₀ : ℕ} (s : LS a) (σ : Fin a → ℕ) : msz σ ≤ bitsS b₀ s σ :=
  le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
theorem bitsS_mb {a b₀ : ℕ} (s : LS a) (σ : Fin a → ℕ) : s.mb σ ≤ bitsS b₀ s σ :=
  le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

/-- The cost of evaluating a condition into the test register. -/
def condC {a : ℕ} (k b₀ : ℕ) (c : LE a) (σ : Fin a → ℕ) : ℕ := (c.steps + 2) * opc k (bitsE b₀ c σ)

/-- The cost of a coin on `k + 1` registers of at most `M` bits. -/
def coinC (k M : ℕ) : ℕ := 2 * U ((k + 1) * (M + 1) + 1) + 2 + nK (nA (k + 1) 0) ((k + 1) * (M + 1) + 2)

/-- One iteration of the meaning of a loop with condition `c` and body meaning `P`. -/
def loopBodyD {a : ℕ} (k b₀ : ℕ) (c : LE a) (P : (Fin a → ℕ) → Rand (Fin a → ℕ)) (σ : Fin a → ℕ) :
    Rand ((Fin a → ℕ) ⊕ (Fin a → ℕ)) :=
  .bind (.work (2 * opc k (bitsE b₀ c σ)) 0) fun _ =>
    if c.eval σ ≠ 0 then Rand.map .inl (.bind (P σ) fun σ' => .bind (.work (condC k b₀ c σ') 0) fun _ => .pure σ')
    else .pure (.inr σ)

/-- **The meaning of a random LOOP program**, each compiled operation declaring its cost. -/
def RS.den {a : ℕ} (k b₀ : ℕ) : RS a → (Fin a → ℕ) → Rand (Fin a → ℕ)
  | .det s, σ => .bind (.work (s.steps σ * opc k (bitsS b₀ s σ)) 0) fun _ => .pure (s.exec σ)
  | .coin i, σ => .bind (.work (coinC k (max b₀ (msz σ))) 0) fun _ => .bind .coin fun b =>
      .pure (Function.update σ i b.toNat)
  | .seq p q, σ => .bind (p.den k b₀ σ) (q.den k b₀)
  | .ite c p q, σ => .bind (.work (condC k b₀ c σ + 2 * opc k (bitsE b₀ c σ)) 0) fun _ =>
      if c.eval σ ≠ 0 then p.den k b₀ σ else q.den k b₀ σ
  | .loop c p, σ => .bind (.work (condC k b₀ c σ) 0) fun _ => .iter σ (loopBodyD k b₀ c (p.den k b₀))

section Compile

variable {k a : ℕ} (ρ : Fin a → Fin (k + 1))

/-- Evaluate `c` into the test register (register 0), leaving the scratch registers clean. -/
def condCode (c : LE a) (t : ℕ) : NCode (k + 1) :=
  .seq (c.code ρ t) (.seq (N.copy 0 (fr k t)) (N.set (fr k t) 0))

/-- Compile a random LOOP program with scratch registers from `t`. -/
def RS.code : RS a → ℕ → NCode (k + 1)
  | .det s, t => s.code ρ t
  | .coin i, _ => N.coin (ρ i)
  | .seq p q, t => .seq (p.code t) (q.code t)
  | .ite c p q, t => .seq (condCode ρ c t) (N.ite (.seq (N.set 0 0) (p.code t)) (.seq (N.set 0 0) (q.code t)))
  | .loop c p, t => .seq (condCode ρ c t) (N.while_ (.seq (N.set 0 0) (.seq (p.code t) (condCode ρ c t))))

variable {ρ}

theorem msz_put0 (σ : Fin a → ℕ) : msz (put ρ 0 σ) ≤ msz σ :=
  msz_put (by simp [msz]) (size_le_msz σ)

theorem clean_put0 (hρ0 : ∀ i, 0 < (ρ i).val) {t : ℕ} (hρt : ∀ i, (ρ i).val < t) (σ : Fin a → ℕ) :
    Clean k t (put ρ 0 σ) := clean_put hρ0 hρt ⟨rfl, fun _ _ => rfl⟩ σ

theorem put0_zero (hρ0 : ∀ i, 0 < (ρ i).val) (σ : Fin a → ℕ) : put ρ 0 σ 0 = 0 :=
  put_apply_of _ _ fun i e => by have := hρ0 i; rw [e] at this; simp at this

/-- The clean state with the value of `c` in the test register: the state of a compiled loop at its test. -/
def condSt (ρ : Fin a → Fin (k + 1)) (c : LE a) (σ : Fin a → ℕ) : Val (k + 1) :=
  Function.update (put ρ 0 σ) 0 (c.eval σ)

/-- The condition code reaches the clean state with the condition's value in the test register. -/
theorem condAt (hρ : Function.Injective ρ) (hρ0 : ∀ i, 0 < (ρ i).val) (c : LE a) {t : ℕ} (b₀ : ℕ)
    (hρt : ∀ i, (ρ i).val < t) (ht1 : 1 ≤ t) (hd : t + c.depth ≤ k + 1) (σ : Fin a → ℕ) :
    DetAt (condCode ρ c t) (put ρ 0 σ) (condSt ρ c σ) (condC k b₀ c σ) := by
  have hdc := LE.one_le_depth c
  have htk : t ≤ k := by omega
  have hT0 : fr k t ≠ 0 := fr_ne_zero htk ht1
  set B := bitsE b₀ c σ with hBdef
  have hσB : msz σ ≤ B := bitsE_msz c σ
  have hmb : c.mb σ ≤ B := bitsE_mb c σ
  have hν : msz (put ρ 0 σ) ≤ B := (msz_put0 σ).trans hσB
  have hc := clean_put0 hρ0 hρt σ
  have hcomp : put ρ 0 σ ∘ ρ = σ := put_comp hρ 0 σ
  have hb : c.Bnd σ B := LE.bnd_of_mb c hmb
  have hsv : Nat.size (c.eval σ) ≤ B := LE.size_eval (fun i => (size_le_msz σ i).trans hσB) hb
  have h₁ := LE.codeAt hρ0 c t hρt (by omega) (put ρ 0 σ) hc.2 hν (by rw [hcomp]; exact hb)
  rw [hcomp] at h₁
  set ν₁ := Function.update (put ρ 0 σ) (fr k t) (c.eval σ) with hν₁
  have hm₁ : msz ν₁ ≤ B := msz_update_le' hν _ hsv
  have h₂ := opAt (nCopyI 0 (fr k t)) (Nat.zero_le B) hm₁
  have e₁ : ν₁ (fr k t) = c.eval σ := by rw [hν₁, Function.update_self]
  rw [e₁] at h₂
  have hm₂ : msz (Function.update ν₁ 0 (c.eval σ)) ≤ B := msz_update_le' hm₁ _ hsv
  have h₃ := opAt (nSetI (fr k t) 0) (B := B) (by simp) hm₂
  refine (h₁.seq (h₂.seq h₃)).mono ?_ ?_
  · have hT : put ρ 0 σ (fr k t) = 0 := hc.2 _ (by rw [fr_val htk])
    funext j
    simp only [hν₁, condSt, Function.update_apply]
    by_cases hj0 : j = 0
    · subst hj0; simp [Ne.symm hT0]
    · by_cases hjT : j = fr k t
      · subst hjT; simp [hT0, hT]
      · simp [hj0, hjT]
  · simp only [condC]; push_cast; ring_nf; exact le_rfl

theorem update_put0_zero (hρ0 : ∀ i, 0 < (ρ i).val) (σ : Fin a → ℕ) :
    Function.update (put ρ 0 σ) 0 0 = put ρ 0 σ := by
  rw [Function.update_eq_self_iff, put0_zero hρ0]

theorem coin_cost_le (b₀ : ℕ) (σ : Fin a → ℕ) :
    2 * U (nsz (put ρ 0 σ) + 1) + 2 + nK (nA (k + 1) 0) (nsz (put ρ 0 σ) + 2) ≤ coinC k (max b₀ (msz σ)) := by
  have hm1 := msz_put0 (ρ := ρ) σ
  have hm2 := le_max_right b₀ (msz σ)
  have h : nsz (put ρ 0 σ) ≤ (k + 1) * (max b₀ (msz σ) + 1) :=
    (nsz_le_msz _).trans (Nat.mul_le_mul_left _ (by omega))
  unfold coinC
  have h1 := U_mono (show nsz (put ρ 0 σ) + 1 ≤ (k + 1) * (max b₀ (msz σ) + 1) + 1 by omega)
  have h2 := nK_mono (le_refl (nA (k + 1) 0))
    (show nsz (put ρ 0 σ) + 2 ≤ (k + 1) * (max b₀ (msz σ) + 1) + 2 by omega)
  omega

theorem condSt_comp (hρ : Function.Injective ρ) (hρ0 : ∀ i, 0 < (ρ i).val) (c : LE a) (σ : Fin a → ℕ) :
    condSt ρ c σ ∘ ρ = σ := funext fun i => by
  have hi : ρ i ≠ 0 := fun e => by have := hρ0 i; rw [e] at this; simp at this
  simp only [condSt, Function.comp_apply, Function.update_of_ne hi, put_apply hρ]

/-- One iteration of a compiled loop with body `P` and condition code `Cc`. -/
def loopBodyC (P Cc : NCode (k + 1)) (ν : Val (k + 1)) : Rand (Val (k + 1) ⊕ Val (k + 1)) :=
  .bind (.work (U (vsize (encN ν))) 0) fun _ =>
    if decide (ν 0 ≠ 0) = true then Rand.map .inl ((ACode.seq (N.set 0 0) (.seq P Cc)).aden ν)
    else .pure (.inr ν)

/-- **One iteration** of a compiled loop refines one iteration of its meaning. -/
theorem loopStep (hρ : Function.Injective ρ) (hρ0 : ∀ i, 0 < (ρ i).val) (c : LE a) (p : RS a) {t : ℕ} {e : ℕ}
    (b₀ : ℕ) (hρt : ∀ i, (ρ i).val < t) (ht1 : 1 ≤ t) (hd : t + c.depth ≤ k + 1) (_hdp : t + p.depth ≤ k + 1)
    (hp : ∀ σ, Ref ((p.code ρ t).aden (put ρ 0 σ)) (p.den k b₀ σ) (put ρ 0) e) (σ : Fin a → ℕ) :
    Ref (loopBodyC (p.code ρ t) (condCode ρ c t) (condSt ρ c σ)) (loopBodyD k b₀ c (p.den k b₀) σ)
      (Sum.map (condSt ρ c) (put ρ 0)) e := by
  set B := bitsE b₀ c σ with hBdef
  have hσB : msz σ ≤ B := bitsE_msz c σ
  have hsv : Nat.size (c.eval σ) ≤ B := LE.size_eval (fun i => (size_le_msz σ i).trans hσB)
    (LE.bnd_of_mb c ((bitsE_mb c σ).trans le_rfl))
  have hm : msz (condSt ρ c σ) ≤ B := msz_update_le' ((msz_put0 σ).trans hσB) _ hsv
  have hU : (U (vsize (encN (condSt ρ c σ))) : ℝ≥0∞) ≤ opc k B := by exact_mod_cast U_le_opc hm
  have h0 : condSt ρ c σ 0 = c.eval σ := by simp [condSt]
  unfold loopBodyC loopBodyD
  refine RefC.work2 (c := opc k B + 0) ?_ ?_
  · by_cases hcv : c.eval σ = 0
    · have ht : decide (condSt ρ c σ 0 ≠ 0) = false := by rw [h0, hcv]; rfl
      rw [ht, if_neg Bool.false_ne_true, if_neg (by simp [hcv])]
      refine (RefC.pt (fun G => ?_) (by rw [cost_pure])).mono zero_le
      rw [tsum_rpure, Sum.map_inr]
      congr 2
      rw [condSt, hcv, update_put0_zero hρ0]
    · have ht : decide (condSt ρ c σ 0 ≠ 0) = true := by rw [h0]; simpa using hcv
      rw [ht, if_pos rfl, if_pos hcv]
      refine RefC.map (f := Sum.inl) (g := Sum.inl) ?_ (fun _ => rfl)
      rw [ACode.aden]
      have h0' := opAt (nSetI (k := k + 1) 0 0) (B := B) (by simp) hm
      have e0 : Function.update (condSt ρ c σ) 0 0 = put ρ 0 σ := by
        rw [condSt, Function.update_idem, update_put0_zero hρ0]
      rw [e0] at h0'
      refine RefC.pt_bind h0'.1 h0'.2 ?_
      rw [ACode.aden]
      have hk : ∀ σ', Ref ((condCode ρ c t).aden (put ρ 0 σ'))
          (Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ') (condSt ρ c) e := fun σ' =>
        RefC.work (q := fun _ => Rand.pure σ') (RefC.pt (condAt hρ hρ0 c b₀ hρt ht1 hd σ').1
          (condAt hρ hρ0 c b₀ hρt ht1 hd σ').2) le_rfl
      have hb := RefC.bind (hp σ) (k₁ := (condCode ρ c t).aden)
        (k₂ := fun σ' => Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ') (F' := condSt ρ c)
        (c' := 0)
        (fun σ' _ => hk σ')
      rw [add_zero] at hb
      exact hb
  · push_cast
    calc (U (vsize (encN (condSt ρ c σ))) : ℝ≥0∞) + (opc k B + 0) ≤ opc k B + (opc k B + 0) := by gcongr
      _ = _ := by ring

/-- The branch of a compiled conditional, after its condition code. -/
def iteBodyC (P Q : NCode (k + 1)) (ν : Val (k + 1)) : Rand (Val (k + 1)) :=
  .bind (.work (U (vsize (encN ν))) 0) fun _ =>
    if decide (ν 0 ≠ 0) = true then (ACode.seq (N.set 0 0) P).aden ν else (ACode.seq (N.set 0 0) Q).aden ν

/-- **A compiled conditional** refines the meaning of the conditional. -/
theorem iteStep (hρ : Function.Injective ρ) (hρ0 : ∀ i, 0 < (ρ i).val) (c : LE a) (p q : RS a) {t : ℕ} {e : ℕ}
    (b₀ : ℕ) (hρt : ∀ i, (ρ i).val < t) (ht1 : 1 ≤ t) (hd : t + c.depth ≤ k + 1)
    (hp : ∀ σ, Ref ((p.code ρ t).aden (put ρ 0 σ)) (p.den k b₀ σ) (put ρ 0) e)
    (hq : ∀ σ, Ref ((q.code ρ t).aden (put ρ 0 σ)) (q.den k b₀ σ) (put ρ 0) e) (σ : Fin a → ℕ) :
    Ref (Rand.bind ((condCode ρ c t).aden (put ρ 0 σ)) (iteBodyC (p.code ρ t) (q.code ρ t)))
      (Rand.bind (Rand.work (condC k b₀ c σ + 2 * opc k (bitsE b₀ c σ)) 0) fun _ =>
        if c.eval σ ≠ 0 then p.den k b₀ σ else q.den k b₀ σ) (put ρ 0) e := by
  have hc := condAt hρ hρ0 c b₀ hρt ht1 hd σ
  set B := bitsE b₀ c σ with hBdef
  have hσB : msz σ ≤ B := bitsE_msz c σ
  have hsv : Nat.size (c.eval σ) ≤ B := LE.size_eval (fun i => (size_le_msz σ i).trans hσB)
    (LE.bnd_of_mb c (bitsE_mb c σ))
  have hm : msz (condSt ρ c σ) ≤ B := msz_update_le' ((msz_put0 σ).trans hσB) _ hsv
  have hU : (U (vsize (encN (condSt ρ c σ))) : ℝ≥0∞) ≤ opc k B := by exact_mod_cast U_le_opc hm
  have h0 : condSt ρ c σ 0 = c.eval σ := by simp [condSt]
  have hz := opAt (nSetI (k := k + 1) 0 0) (B := B) (by simp) hm
  have e0 : Function.update (condSt ρ c σ) 0 0 = put ρ 0 σ := by
    rw [condSt, Function.update_idem, update_put0_zero hρ0]
  rw [e0] at hz
  refine RefC.work (c := condC k b₀ c σ + (U (vsize (encN (condSt ρ c σ))) + (opc k B + 0)))
    (RefC.pt_bind hc.1 hc.2 ?_) ?_
  · unfold iteBodyC
    refine RefC.work_left ?_
    by_cases hcv : c.eval σ = 0
    · have ht : decide (condSt ρ c σ 0 ≠ 0) = false := by rw [h0, hcv]; rfl
      rw [ht, if_neg Bool.false_ne_true, if_neg (by simp [hcv]), ACode.aden]
      exact RefC.pt_bind hz.1 hz.2 (hq σ)
    · have ht : decide (condSt ρ c σ 0 ≠ 0) = true := by rw [h0]; simpa using hcv
      rw [ht, if_pos rfl, if_pos hcv, ACode.aden]
      exact RefC.pt_bind hz.1 hz.2 (hp σ)
  · push_cast
    calc (condC k b₀ c σ : ℝ≥0∞) + (U (vsize (encN (condSt ρ c σ))) + (opc k B + 0))
        ≤ condC k b₀ c σ + (opc k B + (opc k B + 0)) := by gcongr
      _ = _ := by ring

/-- **Compiled random LOOP programs refine their meaning.** -/
theorem RS.ref (hρ : Function.Injective ρ) (hρ0 : ∀ i, 0 < (ρ i).val) (e b₀ : ℕ) :
    ∀ (p : RS a) (t : ℕ), (∀ i, (ρ i).val < t) → 1 ≤ t → t + p.depth ≤ k + 1 → ∀ σ : Fin a → ℕ,
      Ref ((p.code ρ t).aden (put ρ 0 σ)) (p.den k b₀ σ) (put ρ 0) e
  | .det s, t, hρt, ht1, hd, σ => by
    have hB1 : 1 ≤ bitsS b₀ s σ := bitsS_one s σ
    have hσB : msz σ ≤ bitsS b₀ s σ := bitsS_msz s σ
    have hmb : s.mb σ ≤ bitsS b₀ s σ := bitsS_mb s σ
    have hcomp : put ρ 0 σ ∘ ρ = σ := put_comp hρ 0 σ
    have h := LS.codeAt hρ hρ0 hB1 s t hρt ht1 hd (put ρ 0 σ) (clean_put0 hρ0 hρt σ)
      ((msz_put0 σ).trans hσB) (by rw [hcomp]; exact LS.bnd_of_mb s σ hmb)
    rw [hcomp, put_put] at h
    exact RefC.work (RefC.pt h.1 h.2) le_rfl
  | .coin i, t, hρt, ht1, hd, σ => by
    show Ref (ACode.aden (.rnd _ _ (nCoinI (ρ i))) (put ρ 0 σ)) _ _ e
    rw [ACode.aden, RS.den]
    refine RefC.work2 (c := 0) (RefC.coin fun b => RefC.pt (fun G => by rw [tsum_rpure, update_put hρ]) ?_) ?_
    · rw [cost_pure]
    · rw [add_zero]; exact_mod_cast coin_cost_le b₀ σ
  | .seq p q, t, hρt, ht1, hd, σ => by
    simp only [RS.depth] at hd
    have h := (RS.ref hρ hρ0 e b₀ p t hρt ht1 (by omega) σ).bind (F' := put ρ 0) (c' := 0)
      fun σ' _ => RS.ref hρ hρ0 e b₀ q t hρt ht1 (by omega) σ'
    rw [add_zero] at h
    exact h
  | .ite c p q, t, hρt, ht1, hd, σ => by
    simp only [RS.depth] at hd
    rw [RS.code, ACode.aden, RS.den]
    exact iteStep hρ hρ0 c p q b₀ hρt ht1 (by omega) (fun σ' => RS.ref hρ hρ0 e b₀ p t hρt ht1 (by omega) σ')
      (fun σ' => RS.ref hρ hρ0 e b₀ q t hρt ht1 (by omega) σ') σ
  | .loop c p, t, hρt, ht1, hd, σ => by
    simp only [RS.depth] at hd
    have hc := condAt hρ hρ0 c b₀ hρt ht1 (by omega) σ
    rw [RS.code, ACode.aden, RS.den]
    refine RefC.work (c := condC k b₀ c σ + 0) (RefC.pt_bind hc.1 hc.2 ?_) (by simp)
    show Ref (Rand.iter (condSt ρ c σ) (loopBodyC (p.code ρ t) (condCode ρ c t))) _ _ e
    exact Ref.iter (fun ν => ν ∘ ρ) (condSt_comp hρ hρ0 c) (fun ν => ν ∘ ρ) (fun σ => put_comp hρ 0 σ)
      (loopStep hρ hρ0 c p b₀ hρt ht1 (by omega) (by omega)
        (fun σ' => RS.ref hρ hρ0 e b₀ p t hρt ht1 (by omega) σ')) σ

end Compile

end

end RM

end RegularSampling
