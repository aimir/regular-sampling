/-
  M5: simulation of `Rand` programs by abstract programs (`ACode`), at any level.

  * Delayed iterations: `iter (inl s) (delayBody body)` runs `body` but exits one step later; it has the law and the
    cost of `iter s body`. Abstract loops test before their body, so they simulate the delayed form.
  * `Sim.loopA`: a loop `while tst do c`, entered with `tst` true, simulates `iter s body` when each run of `c`
    simulates one step of `body` (continuing exactly when `tst` holds afterwards).
  * `Sim` rules for the primitive constructors.
-/
import RegularSampling.Machine.RM.LawCost

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-! ### Delayed iterations -/

section Delay

variable {σ α : Type} (body : σ → Rand (σ ⊕ α))

/-- The delayed body: continue with the result of `body`, exiting one step later. -/
def delayBody : σ ⊕ α → Rand ((σ ⊕ α) ⊕ α)
  | .inl s => Rand.map .inl (body s)
  | .inr b => .pure (.inr b)

theorem iterLim_delay (s : σ) (b : α) :
    iterLim (fun z w => (delayBody body z).dist w) (.inl s) b = iterLim (fun s z => (body s).dist z) s b := by
  classical
  set D := fun s z => (body s).dist z
  set D' := fun z w => (delayBody body z).dist w
  have hexit : ∀ (V : σ ⊕ α → α → ℝ≥0∞) b' b, stepOp D' V (.inr b') b = if b' = b then 1 else 0 := by
    intro V b' b
    unfold stepOp
    simp only [D', delayBody]
    rw [tsum_rpure]
    rfl
  have hstepL : ∀ (V : σ ⊕ α → α → ℝ≥0∞) s b, stepOp D' V (.inl s) b = ∑' z, (body s).dist z * V z b := by
    intro V s b
    unfold stepOp
    simp only [D', delayBody]
    rw [tsum_rmap]
    rfl
  apply le_antisymm
  · let V : σ ⊕ α → α → ℝ≥0∞ := fun z b => Sum.elim (fun s => iterLim D s b) (fun b' => if b' = b then 1 else 0) z
    refine iterLim_le_of_super D' V (fun z b => ?_) (.inl s) b
    cases z with
    | inl s => rw [hstepL]; show _ ≤ iterLim D s b; rw [iterLim_fix D s b]; exact le_rfl
    | inr b' => rw [hexit]; exact le_rfl
  · refine iterLim_le_of_super D (fun s b => iterLim D' (.inl s) b) (fun s b => le_of_eq ?_) s b
    rw [iterLim_fix D' (.inl s) b, hstepL]
    unfold stepOp
    refine tsum_congr fun z => ?_
    cases z with
    | inl s' => rfl
    | inr b' => simp only [Sum.elim_inr]; rw [iterLim_fix D' (.inr b') b, hexit]

theorem dist_iter_delay (s : σ) (b : α) : (Rand.iter (.inl s) (delayBody body)).dist b = (Rand.iter s body).dist b := by
  rw [dist_iter, dist_iter]
  exact iterLim_delay body s b

theorem iterCostLim_delay (e : ℕ) (s : σ) :
    iterCostLim (fun z w => (delayBody body z).dist w) (fun z => (delayBody body z).cost e) (.inl s) =
      iterCostLim (fun s z => (body s).dist z) (fun s => (body s).cost e) s := by
  set D := fun s z => (body s).dist z
  set D' := fun z w => (delayBody body z).dist w
  set K := fun s => (body s).cost e
  set K' := fun z => (delayBody body z).cost e
  have hK'l : ∀ s, K' (.inl s) = K s := fun s => cost_map e _ _
  have hK'r : ∀ b, K' (.inr b) = 0 := fun b => cost_pure e _
  have hexit : ∀ (Φ : σ ⊕ α → ℝ≥0∞) b, costOp D' K' Φ (.inr b) = 0 := by
    intro Φ b
    unfold costOp
    rw [hK'r]
    simp only [D', delayBody]
    rw [tsum_rpure]
    simp
  have hstepL : ∀ (Φ : σ ⊕ α → ℝ≥0∞) s, costOp D' K' Φ (.inl s) = K s + ∑' z, (body s).dist z * Φ z := by
    intro Φ s
    unfold costOp
    rw [hK'l]
    simp only [D', delayBody]
    rw [tsum_rmap]
    rfl
  apply le_antisymm
  · let Φ : σ ⊕ α → ℝ≥0∞ := fun z => Sum.elim (fun s => iterCostLim D K s) (fun _ => 0) z
    refine iterCost_le_of_super D' K' Φ (fun z => ?_) (.inl s)
    cases z with
    | inl s => rw [hstepL]; show _ ≤ iterCostLim D K s; rw [iterCostLim_fix D K s]; exact le_rfl
    | inr b => rw [hexit]; exact le_rfl
  · refine iterCost_le_of_super D K (fun s => iterCostLim D' K' (.inl s)) (fun s => le_of_eq ?_) s
    rw [iterCostLim_fix D' K' (.inl s), hstepL]
    unfold costOp
    congr 1
    refine tsum_congr fun z => ?_
    cases z with
    | inl s' => rfl
    | inr b' => simp only [Sum.elim_inr]; rw [iterCostLim_fix D' K' (.inr b'), hexit, mul_zero]

theorem cost_iter_delay (e : ℕ) (s : σ) : (Rand.iter (.inl s) (delayBody body)).cost e = (Rand.iter s body).cost e := by
  have h1 : (Rand.iter (.inl s) (delayBody body)).cost e =
      iterCostLim (fun z w => (delayBody body z).dist w) (fun z => (delayBody body z).cost e) (.inl s) := by
    unfold iterCostLim; exact cost_iter e _ _
  have h2 : (Rand.iter s body).cost e = iterCostLim (fun s z => (body s).dist z) (fun s => (body s).cost e) s := by
    unfold iterCostLim; exact cost_iter e _ _
  rw [h1, h2, iterCostLim_delay]

end Delay

/-- A weighted sum below a bound on the support (total mass at most one). -/
theorem tsum_mul_le_of_supp {α : Type} (p : Rand α) {H : α → ℝ≥0∞} {c : ℝ≥0∞}
    (hH : ∀ y, p.dist y ≠ 0 → H y ≤ c) : ∑' y, p.dist y * H y ≤ c := by
  refine (tsum_le_supp p.dist H (fun _ => c) hH).trans ?_
  rw [ENNReal.tsum_mul_right]
  calc (∑' y, p.dist y) * c ≤ 1 * c := by gcongr; exact mass_le_one p
    _ = c := one_mul c

/-! ### Loops of abstract programs -/

section Loops

variable {r : ℕ} {σ : Type} {abs : List (Col r) → σ} {Inv : List (Col r) → Prop} {e : ℕ}

/-- **Loops simulate iterations.** A loop `while tst do c`, entered with `tst` true, simulates `iter (h a) body` when
each run of `c` from a state satisfying `I` and `tst` simulates one step of `body` (through `h` to continue, `f` to
exit, decided by `tst` afterwards), the tests cost at most `K₀`, and each step of `body` costs at least one. -/
theorem Sim.loopA {S β : Type} (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) (c : ACode abs Inv)
    (body : S → Rand (S ⊕ β)) (h : σ → S) (f : σ → β) (I : σ → Prop) (K K₀ : ℝ≥0∞)
    (hc : ∀ a, I a → tst a = true →
      Sim (c.aden a) (fun a' => if tst a' then Sum.inl (h a') else Sum.inr (f a')) (body (h a)) K e)
    (hinv : ∀ a, I a → tst a = true → ∀ a', (c.aden a).dist a' ≠ 0 → I a')
    (hκ : ∀ a, I a → (κ a : ℝ≥0∞) ≤ K₀) (hcost : ∀ s, 1 ≤ (body s).cost e) :
    ∀ a, I a → tst a = true → Sim ((ACode.loop tst κ impl c).aden a) f (Rand.iter (h a) body) (2 * (K + K₀)) e := by
  classical
  intro a ha ht
  set g : σ → S ⊕ β := fun a => if tst a then Sum.inl (h a) else Sum.inr (f a) with hg
  set b₁ : σ → Rand (σ ⊕ σ) := fun a => .bind (.work (κ a) 0) fun _ =>
    if tst a then Rand.map .inl (c.aden a) else .pure (.inr a) with hb₁
  have hloop : (ACode.loop tst κ impl c).aden a = Rand.iter a b₁ := rfl
  have hstep : ∀ a, I a → Sim (b₁ a) (Sum.map g f) (delayBody body (g a)) (K + K₀) e := by
    intro a ha
    by_cases hta : tst a = true
    · have hga : g a = .inl (h a) := by simp [hg, hta]
      rw [hga]
      obtain ⟨hl, hco⟩ := hc a ha hta
      refine ⟨fun G => ?_, ?_⟩
      · simp only [hb₁, hta, if_true, delayBody]
        rw [tsum_work, tsum_rmap, tsum_rmap]
        exact hl (fun z => G (.inl z))
      · simp only [hb₁, hta, if_true, delayBody]
        rw [ACode.cost_bind_work0, cost_map, cost_map]
        calc (κ a : ℝ≥0∞) + (c.aden a).cost 0 ≤ K₀ + K * ((body (h a)).cost e + 1) := add_le_add (hκ a ha) hco
          _ ≤ (K + K₀) * ((body (h a)).cost e + 1) := by
              rw [add_mul, add_comm]
              gcongr
              calc K₀ = K₀ * 1 := (mul_one _).symm
                _ ≤ K₀ * ((body (h a)).cost e + 1) := by gcongr; exact le_add_self
    · have hga : g a = .inr (f a) := by simp [hg, hta]
      rw [hga]
      refine ⟨fun G => ?_, ?_⟩
      · simp only [hb₁, hta, Bool.false_eq_true, if_false, delayBody]
        rw [tsum_work, tsum_rpure, tsum_rpure]
        rfl
      · simp only [hb₁, hta, Bool.false_eq_true, if_false, delayBody]
        rw [ACode.cost_bind_work0, cost_pure, cost_pure, add_zero, zero_add, mul_one]
        exact (hκ a ha).trans le_add_self
  have hinv' : ∀ a, I a → ∀ a', (b₁ a).dist (.inl a') ≠ 0 → I a' := by
    intro a ha a' hd
    by_cases hta : tst a = true
    · simp only [hb₁, hta, if_true] at hd
      rw [dist_bind, tsum_unit, dist_work, one_mul, dist_map_eq] at hd
      obtain ⟨x, hx⟩ : ∃ x, (if (Sum.inl x : σ ⊕ σ) = .inl a' then (c.aden a).dist x else 0) ≠ 0 :=
        not_forall.mp (fun hn => hd (ENNReal.tsum_eq_zero.mpr hn))
      by_cases hxa : (Sum.inl x : σ ⊕ σ) = .inl a'
      · rw [if_pos hxa] at hx
        rw [Sum.inl.injEq] at hxa
        exact hxa ▸ hinv a ha hta x hx
      · rw [if_neg hxa] at hx; exact absurd rfl hx
    · simp only [hb₁, hta, Bool.false_eq_true, if_false] at hd
      rw [dist_bind, tsum_unit, dist_work, one_mul, dist_pure_ne (by simp)] at hd
      exact absurd rfl hd
  have hcont : ∀ t, ∑' t', (delayBody body t).dist (.inl t') ≤ (delayBody body t).cost e := by
    intro t
    cases t with
    | inl s =>
      simp only [delayBody]
      rw [cost_map]
      refine le_trans ?_ (hcost s)
      have : ∀ t' : S ⊕ β, (Rand.map (Sum.inl : S ⊕ β → (S ⊕ β) ⊕ β) (body s)).dist (Sum.inl t') =
          (body s).dist t' := by
        intro t'
        rw [dist_map_eq, tsum_eq_single t' (fun x hx => by simp [hx])]
        simp
      simp_rw [this]
      exact mass_le_one _
    | inr b =>
      simp only [delayBody]
      rw [cost_pure]
      simp [dist_pure_ne]
  have hsim := Sim.iter b₁ (delayBody body) g f I (K + K₀) hstep hinv' hcont a ha
  have hga : g a = .inl (h a) := by simp [hg, ht]
  rw [hga] at hsim
  rw [hloop]
  refine ⟨fun G => ?_, ?_⟩
  · rw [hsim.1 G]
    exact tsum_congr fun b => by rw [dist_iter_delay]
  · rw [← cost_iter_delay body e (h a)]; exact hsim.2

/-- **Unfolding a loop** (law): one test, then the body and the loop again, or exit. -/
theorem tsum_aden_loop (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) (c : ACode abs Inv) (a : σ)
    (G : σ → ℝ≥0∞) :
    ∑' y, ((ACode.loop tst κ impl c).aden a).dist y * G y =
      if tst a then ∑' a', (c.aden a).dist a' * ∑' y, ((ACode.loop tst κ impl c).aden a').dist y * G y
      else G a := by
  classical
  set body : σ → Rand (σ ⊕ σ) := fun a => .bind (.work (κ a) 0) fun _ =>
    if tst a then Rand.map .inl (c.aden a) else .pure (.inr a) with hbody
  have hl : ∀ a, (ACode.loop tst κ impl c).aden a = Rand.iter a body := fun _ => rfl
  have hd : ∀ a y, ((ACode.loop tst κ impl c).aden a).dist y = iterLim (fun s z => (body s).dist z) a y := by
    intro a y; rw [hl, dist_iter]; rfl
  simp_rw [hd]
  have e : ∀ y, iterLim (fun s z => (body s).dist z) a y * G y =
      ∑' z, (body a).dist z * (Sum.elim (fun s' => iterLim (fun s z => (body s).dist z) s' y)
        (fun b => if b = y then 1 else 0) z * G y) := by
    intro y
    rw [iterLim_fix, stepOp, ← ENNReal.tsum_mul_right]
    simp only [mul_assoc]
  rw [tsum_congr e, ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  have e2 : ∀ z : σ ⊕ σ, ∑' y, Sum.elim (fun s' => iterLim (fun s z => (body s).dist z) s' y)
      (fun b => if b = y then 1 else 0) z * G y =
      Sum.elim (fun s' => ∑' y, iterLim (fun s z => (body s).dist z) s' y * G y) G z := by
    intro z
    cases z with
    | inl s' => rfl
    | inr b => simp only [Sum.elim_inr]; exact tsum_dl b G
  simp_rw [e2]
  rw [hbody]
  dsimp only
  rw [tsum_work]
  split_ifs
  · rw [tsum_rmap]; rfl
  · rw [tsum_rpure]; rfl

/-- **Unfolding a loop** (cost). -/
theorem cost_aden_loop (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) (c : ACode abs Inv) (a : σ) :
    ((ACode.loop tst κ impl c).aden a).cost 0 = κ a +
      if tst a then (c.aden a).cost 0 + ∑' a', (c.aden a).dist a' * ((ACode.loop tst κ impl c).aden a').cost 0
      else 0 := by
  classical
  set body : σ → Rand (σ ⊕ σ) := fun a => .bind (.work (κ a) 0) fun _ =>
    if tst a then Rand.map .inl (c.aden a) else .pure (.inr a) with hbody
  have hl : ∀ a, ((ACode.loop tst κ impl c).aden a).cost 0 =
      iterCostLim (fun s z => (body s).dist z) (fun s => (body s).cost 0) a := by
    intro a; unfold iterCostLim; exact cost_iter 0 a body
  rw [hl, iterCostLim_fix, costOp]
  rw [hbody]
  dsimp only
  rw [ACode.cost_bind_work0, tsum_work, add_assoc]
  congr 1
  split_ifs
  · rw [cost_map, tsum_rmap]
    congr 1
  · rw [cost_pure, tsum_rpure]
    try simp

/-- **Cost of a ranked loop with a budget**: if the test and each run of the body cost at most `C (B a)`, the body
lowers the rank and does not raise the budget, the loop costs at most `(2 rank + 2) C (B a)`. -/
theorem cost_loop_budget (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) (c : ACode abs Inv)
    (rank B : σ → ℕ) (C : ℕ → ℝ≥0∞) (hC : Monotone C) (I : σ → Prop)
    (hκ : ∀ a, I a → (κ a : ℝ≥0∞) ≤ C (B a)) (hc : ∀ a, I a → tst a = true → (c.aden a).cost 0 ≤ C (B a))
    (hsupp : ∀ a, I a → tst a = true → ∀ a', (c.aden a).dist a' ≠ 0 → I a' ∧ rank a' < rank a ∧ B a' ≤ B a) :
    ∀ a, I a → ((ACode.loop tst κ impl c).aden a).cost 0 ≤ (2 * rank a + 2 : ℕ) * C (B a) := by
  intro a
  induction hr : rank a using Nat.strong_induction_on generalizing a with
  | _ R ih =>
    intro ha
    rw [cost_aden_loop]
    by_cases ht : tst a = true
    · rw [if_pos ht]
      have hstep : ∑' a', (c.aden a).dist a' * ((ACode.loop tst κ impl c).aden a').cost 0 ≤
          ((2 * R : ℕ) : ℝ≥0∞) * C (B a) := by
        refine tsum_mul_le_of_supp _ fun a' ha' => ?_
        obtain ⟨hI', hr', hB'⟩ := hsupp a ha ht a' ha'
        calc ((ACode.loop tst κ impl c).aden a').cost 0 ≤ ((2 * rank a' + 2 : ℕ) : ℝ≥0∞) * C (B a') :=
              ih (rank a') (hr ▸ hr') a' rfl hI'
          _ ≤ ((2 * R : ℕ) : ℝ≥0∞) * C (B a) := by
              gcongr
              · exact_mod_cast (show 2 * rank a' + 2 ≤ 2 * R by omega)
              · exact hC hB'
      calc (κ a : ℝ≥0∞) + ((c.aden a).cost 0 + ∑' a', (c.aden a).dist a' * ((ACode.loop tst κ impl c).aden a').cost 0)
          ≤ C (B a) + (C (B a) + ((2 * R : ℕ) : ℝ≥0∞) * C (B a)) :=
            add_le_add (hκ a ha) (add_le_add (hc a ha ht) hstep)
        _ = ((2 * R + 2 : ℕ) : ℝ≥0∞) * C (B a) := by push_cast; ring
    · rw [if_neg ht, add_zero]
      calc (κ a : ℝ≥0∞) ≤ C (B a) := hκ a ha
        _ = (1 : ℕ) * C (B a) := by simp
        _ ≤ ((2 * R + 2 : ℕ) : ℝ≥0∞) * C (B a) := by gcongr; exact_mod_cast (show 1 ≤ 2 * R + 2 by omega)

/-- **The support of a loop**: from a state satisfying an invariant preserved by the body, every result satisfies
the invariant and fails the test. -/
theorem supp_aden_loop (tst : σ → Bool) (κ : σ → ℕ) (impl : TestImpl abs Inv tst κ) (c : ACode abs Inv) (I : σ → Prop)
    (hinv : ∀ a, I a → tst a = true → ∀ a', (c.aden a).dist a' ≠ 0 → I a') :
    ∀ a, I a → ∀ y, ((ACode.loop tst κ impl c).aden a).dist y ≠ 0 → I y ∧ tst y = false := by
  classical
  intro a ha y hy
  set body : σ → Rand (σ ⊕ σ) := fun a => .bind (.work (κ a) 0) fun _ =>
    if tst a then Rand.map .inl (c.aden a) else .pure (.inr a) with hbody
  have hd : ((ACode.loop tst κ impl c).aden a).dist y = iterLim (fun s z => (body s).dist z) a y := by
    show (Rand.iter a body).dist y = _
    rw [dist_iter]; rfl
  rw [hd] at hy
  refine iterLim_supp (fun s z => (body s).dist z) I (fun y => I y ∧ tst y = false) (fun x hx z hz => ?_) a ha y hy
  simp only [hbody] at hz
  rw [dist_bind, tsum_unit, dist_work, one_mul] at hz
  by_cases ht : tst x = true
  · rw [if_pos ht, dist_map_eq] at hz
    obtain ⟨w, hw⟩ : ∃ w, (if (Sum.inl w : σ ⊕ σ) = z then (c.aden x).dist w else 0) ≠ 0 :=
      not_forall.mp (fun hn => hz (ENNReal.tsum_eq_zero.mpr hn))
    by_cases hwz : (Sum.inl w : σ ⊕ σ) = z
    · rw [if_pos hwz] at hw; subst hwz; exact hinv x hx ht w hw
    · rw [if_neg hwz] at hw; exact absurd rfl hw
  · rw [if_neg ht] at hz
    by_cases hz' : (Sum.inr x : σ ⊕ σ) = z
    · subst hz'; exact ⟨hx, by simpa using ht⟩
    · rw [dist_pure_ne hz'] at hz; exact absurd rfl hz

end Loops

end

end RM

end RegularSampling
