/-
  M5: the cost of a random LOOP loop against an iteration, under a state invariant.

  `RS.loop_cost_le_xi` is `RS.loop_cost_le_x` with the round hypotheses required only on states satisfying an
  invariant `Inv` that the iteration preserves and the start state satisfies, and with the exit overhead bounded in
  expectation over the round's law (`hovE`) rather than pointwise.
-/
import RegularSampling.Machine.RM.NLoopCost

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

section Loop

variable {a : ℕ} {e : ℕ}

/-- **The cost of a loop against an iteration under an invariant**, with the exit test paid, in expectation, by the
round that exits. -/
theorem RS.loop_cost_le_xi {S β : Type} (k b₀ : ℕ) (c : LE a) (p : RS a) (body : S → Rand (S ⊕ β))
    (Inv : S → Prop) (hpres : ∀ s s', Inv s → (body s).dist (.inl s') ≠ 0 → Inv s')
    (E : S → Fin a → ℕ) (Eout : β → Fin a → ℕ) (dE : (Fin a → ℕ) → S) (hdE : ∀ s, dE (E s) = s)
    (dOut : (Fin a → ℕ) → β) (hdOut : ∀ b, dOut (Eout b) = b)
    (hcE : ∀ s, c.eval (E s) ≠ 0) (hcOut : ∀ b, c.eval (Eout b) = 0) (K K₀ : ℝ≥0∞)
    (hstep : ∀ s, Inv s → Impl (Rand.bind (p.den k b₀ (E s)) fun σ' => Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ =>
      Rand.pure σ') (body s) (Sum.elim E Eout) K e)
    (hov : ∀ s, Inv s → (2 * opc k (bitsE b₀ c (E s)) : ℝ≥0∞) ≤ K₀ * ((body s).cost e + 1))
    (K₂ : ℝ≥0∞) (hovE : ∀ s, Inv s → ∑' y, (body s).dist y *
      Sum.elim (fun _ => 0) (fun b => ((2 * opc k (bitsE b₀ c (Eout b)) : ℕ) : ℝ≥0∞)) y ≤ K₂ * ((body s).cost e + 1))
    (hcost : ∀ s, 1 ≤ (body s).cost e) (s₀ : S) (hs₀ : Inv s₀) :
    (Rand.iter (E s₀) (loopBodyD k b₀ c (p.den k b₀))).cost 0 ≤
      2 * (K + K₀ + K₂) * ((Rand.iter s₀ body).cost e + 1) := by
  classical
  let F : S ⊕ β → Fin a → ℕ := Sum.elim E Eout
  let fi : (Fin a → ℕ) → S ⊕ β := fun σ => if c.eval σ ≠ 0 then .inl (dE σ) else .inr (dOut σ)
  have hfi : ∀ x, fi (F x) = x := by
    intro x
    rcases x with s | b
    · simp [fi, F, hcE s, hdE]
    · simp [fi, F, hcOut b, hdOut]
  -- law-only steps (for the simulation of the delayed iteration)
  let RP : S ⊕ β → Prop := Sum.elim Inv (fun _ => True)
  have hlaw : ∀ x, RP x → Impl (loopBodyD k b₀ c (p.den k b₀) (F x)) (delayBody body x) (Sum.map F Eout) ⊤ e := by
    intro x hx
    rcases x with s | b
    · refine Impl.top_of_law fun G => ?_
      simp only [F, Sum.elim_inl]
      unfold loopBodyD
      rw [if_pos (hcE s), tsum_work, delayBody, tsum_rmap, tsum_rmap, (hstep s hx).1 (fun z => G (.inl z))]
      refine tsum_congr fun w => ?_
      rcases w with w | w <;> rfl
    · refine Impl.top_of_law fun G => ?_
      simp only [F, Sum.elim_inr]
      unfold loopBodyD
      rw [if_neg (by simp [hcOut b]), tsum_work, delayBody, tsum_rpure, tsum_rpure]
      rfl
  set Dc : (Fin a → ℕ) → (Fin a → ℕ) ⊕ (Fin a → ℕ) → ℝ≥0∞ := fun σ x => (loopBodyD k b₀ c (p.den k b₀) σ).dist x
  set Kc : (Fin a → ℕ) → ℝ≥0∞ := fun σ => (loopBodyD k b₀ c (p.den k b₀) σ).cost 0
  set Da : S ⊕ β → (S ⊕ β) ⊕ β → ℝ≥0∞ := fun x z => (delayBody body x).dist z
  set Ka : S ⊕ β → ℝ≥0∞ := fun x => (delayBody body x).cost e
  let Reach : (Fin a → ℕ) → Prop := fun σ => ∃ x, RP x ∧ σ = F x
  have hsim : ∀ σ, Reach σ → ∀ H : (S ⊕ β) ⊕ β → ℝ≥0∞,
      ∑' z, Dc σ z * H (Sum.map fi dOut z) = ∑' w, Da (fi σ) w * H w := by
    rintro σ ⟨x, hx, rfl⟩ H
    simp only [Dc, Da]
    rw [(hlaw x hx).1 (fun z => H (Sum.map fi dOut z)), hfi]
    refine tsum_congr fun w => ?_
    rcases w with w | w <;> simp [hfi, hdOut]
  have hinv : ∀ σ, Reach σ → ∀ σ', Dc σ (.inl σ') ≠ 0 → Reach σ' := by
    rintro σ ⟨x, hx, rfl⟩ σ' hσ'
    obtain ⟨w, hw0, hw⟩ := (hlaw x hx).supp hσ'
    rcases w with w | w
    · refine ⟨w, ?_, by simpa using hw⟩
      rcases x with s | b
      · rcases w with s' | b'
        · refine hpres s s' hx ?_
          have := Rand.map_dist_injective (Sum.inl : S ⊕ β → (S ⊕ β) ⊕ β) Sum.inl_injective (body s) (.inl s')
          simp only [delayBody] at hw0
          rwa [this] at hw0
        · trivial
      · exfalso; apply hw0; simp only [delayBody]; exact dist_pure_ne Sum.inr_ne_inl
    · simp at hw
  -- split the cost into continuing and exit parts
  let Kcont : (Fin a → ℕ) → ℝ≥0∞ := fun σ => if c.eval σ ≠ 0 then Kc σ else 0
  let Kexit : (Fin a → ℕ) → ℝ≥0∞ := fun σ => if (∃ b, σ = Eout b) then Kc σ else 0
  have hsplit : iterCostLim Dc Kc (E s₀) ≤ iterCostLim Dc (fun σ => Kcont σ + Kexit σ) (E s₀) := by
    have := iterCostLim_sim Dc Dc id id Reach Kc (fun σ => Kcont σ + Kexit σ) (fun σ hσ => by
        obtain ⟨x, hx, rfl⟩ := hσ
        rcases x with s | b
        · simp [Kcont, F, hcE s]
        · have : ∃ b', id (Eout b) = Eout b' := ⟨b, rfl⟩
          simp only [Kcont, Kexit, F, Sum.elim_inr, id, hcOut b, ne_eq, not_true_eq_false, if_false, zero_add] at this ⊢
          rw [if_pos this])
      (fun σ _ H => by simp) hinv (E s₀) ⟨.inl s₀, hs₀, rfl⟩
    simpa using this
  -- the exit cost is moved to the round before it
  let Kn : (Fin a → ℕ) → ℝ≥0∞ := fun σ => Kcont σ + ∑' x, Dc σ x * Sum.elim Kexit (fun _ => 0) x
  have hpot : ∀ σ, iterCostLim Dc (fun σ => Kcont σ + Kexit σ) σ ≤ iterCostLim Dc Kn σ + Kexit σ := by
    intro σ
    refine iterCost_le_of_super Dc _ (fun σ => iterCostLim Dc Kn σ + Kexit σ) (fun σ => ?_) σ
    unfold costOp
    rw [iterCostLim_fix Dc Kn σ]
    unfold costOp
    have hs : ∑' x, Dc σ x * Sum.elim (fun σ => iterCostLim Dc Kn σ + Kexit σ) (fun _ => 0) x =
        ∑' x, Dc σ x * Sum.elim (iterCostLim Dc Kn) (fun _ => 0) x +
          ∑' x, Dc σ x * Sum.elim Kexit (fun _ => 0) x := by
      rw [← ENNReal.tsum_add]
      refine tsum_congr fun x => ?_
      rcases x with σ' | b <;> simp [mul_add]
    rw [hs]
    simp only [Kn]
    exact le_of_eq (by ring)
  have hcont := Sim.iterCost_dom Dc Da Kn Ka fi dOut Reach (K + K₀ + K₂) (fun σ hσ => by
      obtain ⟨x, hx, rfl⟩ := hσ
      rcases x with s | b
      · have hfiE : fi (E s) = .inl s := hfi (.inl s)
        show Kn (E s) ≤ (K + K₀ + K₂) * (Ka (fi (E s)) + 1)
        rw [hfiE]
        have hA : Kcont (E s) ≤ (K + K₀) * (Ka (.inl s) + 1) := by
          simp only [Kcont, if_pos (hcE s), Kc, Ka, delayBody, cost_map]
          rw [loopBodyD_cost, if_pos (hcE s)]
          have hb := (hstep s hx).2
          rw [cost_bind] at hb
          have e1 : ∀ σ', (Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ').cost 0 =
              (condC k b₀ c σ' : ℝ≥0∞) := by
            intro σ'; rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_pure]; simp
          simp only [e1] at hb
          calc ((2 * opc k (bitsE b₀ c (E s)) : ℕ) : ℝ≥0∞) + ((p.den k b₀ (E s)).cost 0 +
                ∑' σ', (p.den k b₀ (E s)).dist σ' * (condC k b₀ c σ' : ℝ≥0∞))
              ≤ K₀ * ((body s).cost e + 1) + K * ((body s).cost e + 1) := by
                gcongr
                exact_mod_cast hov s hx
            _ = (K + K₀) * ((body s).cost e + 1) := by ring
        have hB : ∑' x, Dc (E s) x * Sum.elim Kexit (fun _ => 0) x ≤ K₂ * (Ka (.inl s) + 1) := by
          have e2 : ∑' x, Dc (E s) x * Sum.elim Kexit (fun _ => 0) x =
              ∑' σ', (Rand.bind (p.den k b₀ (E s)) fun σ' => Rand.bind (Rand.work (condC k b₀ c σ') 0)
                fun _ => Rand.pure σ').dist σ' * Kexit σ' := by
            simp only [Dc]
            unfold loopBodyD
            rw [if_pos (hcE s), tsum_work, tsum_rmap]
            rfl
          rw [e2, (hstep s hx).1 Kexit]
          have e3 : ∀ y : S ⊕ β, Kexit (Sum.elim E Eout y) = Sum.elim (fun _ => 0)
              (fun b => ((2 * opc k (bitsE b₀ c (Eout b)) : ℕ) : ℝ≥0∞)) y := by
            intro y
            rcases y with s' | b
            · simp only [Kexit, Sum.elim_inl]
              rw [if_neg]
              rintro ⟨b, hb⟩
              have := hcOut b; rw [← hb] at this; exact hcE s' this
            · simp only [Kexit, Sum.elim_inr]
              rw [if_pos ⟨b, rfl⟩]
              simp only [Kc, loopBodyD_cost, hcOut b, ne_eq, not_true_eq_false, if_false, add_zero]
          simp_rw [e3]
          simp only [Ka, delayBody, cost_map]
          exact hovE s hx
        calc Kn (E s) = Kcont (E s) + ∑' x, Dc (E s) x * Sum.elim Kexit (fun _ => 0) x := rfl
          _ ≤ (K + K₀) * (Ka (.inl s) + 1) + K₂ * (Ka (.inl s) + 1) := add_le_add hA hB
          _ = (K + K₀ + K₂) * (Ka (.inl s) + 1) := by ring
      · have e4 : ∑' x, Dc (Eout b) x * Sum.elim Kexit (fun _ => 0) x = 0 := by
          refine ENNReal.tsum_eq_zero.2 fun x => ?_
          rcases x with σ' | b'
          · simp only [Dc]
            unfold loopBodyD
            rw [if_neg (by simp [hcOut b]), dist_bind, tsum_unit, dist_work, one_mul, dist_pure_ne (by simp),
              zero_mul]
          · simp
        show Kn (Sum.elim E Eout (.inr b)) ≤ _
        simp only [Kn, Sum.elim_inr, e4, add_zero, Kcont, hcOut b, ne_eq, not_true_eq_false, if_false]
        exact zero_le)
    hsim hinv (dist_delay_inl_le body e hcost) (E s₀) ⟨.inl s₀, hs₀, rfl⟩
  have hc0 : (Rand.iter (E s₀) (loopBodyD k b₀ c (p.den k b₀))).cost 0 = iterCostLim Dc Kc (E s₀) := by
    unfold iterCostLim; exact cost_iter 0 _ _
  have hca : iterCostLim Da Ka (fi (E s₀)) = (Rand.iter s₀ body).cost e := by
    have : fi (E s₀) = .inl s₀ := hfi (.inl s₀)
    rw [this, ← cost_iter_delay body e s₀]
    unfold iterCostLim; exact (cost_iter e _ _).symm
  have hKe : Kexit (E s₀) = 0 := by
    simp only [Kexit]
    rw [if_neg]
    rintro ⟨b, hb⟩
    have := hcOut b; rw [← hb] at this; exact hcE s₀ this
  rw [hc0]
  calc iterCostLim Dc Kc (E s₀) ≤ iterCostLim Dc (fun σ => Kcont σ + Kexit σ) (E s₀) := hsplit
    _ ≤ iterCostLim Dc Kn (E s₀) + Kexit (E s₀) := hpot _
    _ = iterCostLim Dc Kn (E s₀) := by rw [hKe, add_zero]
    _ ≤ 2 * (K + K₀ + K₂) * (iterCostLim Da Ka (fi (E s₀)) + 1) := hcont
    _ = _ := by rw [hca]



theorem iterCostAux_mono_K_on {σ α : Type} (D : σ → σ ⊕ α → ℝ≥0∞) {K K' : σ → ℝ≥0∞} (P : σ → Prop)
    (hP : ∀ s, P s → ∀ s', D s (.inl s') ≠ 0 → P s') (h : ∀ s, P s → K s ≤ K' s) :
    ∀ N s, P s → iterCostAux D K N s ≤ iterCostAux D K' N s
  | 0, _, _ => le_rfl
  | N + 1, s, hs => by
    rw [iterCostAux, iterCostAux]
    refine add_le_add (h s hs) (ENNReal.tsum_le_tsum fun x => ?_)
    by_cases hx : D s x = 0
    · simp [hx]
    · gcongr
      cases x with
      | inl s' => exact iterCostAux_mono_K_on D P hP h N s' (hP s hs s' hx)
      | inr _ => exact le_rfl

theorem iterCostLim_mono_on {σ α : Type} (D : σ → σ ⊕ α → ℝ≥0∞) {K K' : σ → ℝ≥0∞} (P : σ → Prop)
    (hP : ∀ s, P s → ∀ s', D s (.inl s') ≠ 0 → P s') (h : ∀ s, P s → K s ≤ K' s) (s : σ) (hs : P s) :
    iterCostLim D K s ≤ iterCostLim D K' s :=
  iSup_mono fun N => iterCostAux_mono_K_on D P hP h N s hs

/-- `iterCost_dom` with the continuation bound only at the images of invariant states. -/
theorem iterCost_dom_on {σ τ α β : Type} (Dc : σ → σ ⊕ α → ℝ≥0∞) (Da : τ → τ ⊕ β → ℝ≥0∞) (Kc : σ → ℝ≥0∞)
    (Ka : τ → ℝ≥0∞) (h : σ → τ) (f : α → β) (Inv : σ → Prop) (K : ℝ≥0∞)
    (hK : ∀ x, Inv x → Kc x ≤ K * (Ka (h x) + 1))
    (hsim : ∀ x, Inv x → ∀ H : τ ⊕ β → ℝ≥0∞, ∑' z, Dc x z * H (Sum.map h f z) = ∑' w, Da (h x) w * H w)
    (hinv : ∀ x, Inv x → ∀ x', Dc x (.inl x') ≠ 0 → Inv x')
    (hcont : ∀ x, Inv x → ∑' t', Da (h x) (.inl t') ≤ Ka (h x)) :
    ∀ s, Inv s → iterCostLim Dc Kc s ≤ 2 * K * (iterCostLim Da Ka (h s) + 1) := by
  classical
  intro s hs
  let P : τ → Prop := fun t => ∃ x, Inv x ∧ h x = t
  have hP : ∀ t, P t → ∀ t', Da t (.inl t') ≠ 0 → P t' := by
    rintro t ⟨x, hx, rfl⟩ t' ht'
    have e := hsim x hx (fun w => if w = .inl t' then 1 else 0)
    have e2 : ∑' w, Da (h x) w * (if w = (.inl t' : τ ⊕ β) then 1 else 0) = Da (h x) (.inl t') := by
      rw [tsum_eq_single (.inl t') (fun w hw => by simp [hw]), if_pos rfl, mul_one]
    rw [e2] at e
    rw [← e] at ht'
    obtain ⟨z, hz⟩ : ∃ z, Dc x z * (if Sum.map h f z = .inl t' then 1 else 0) ≠ 0 :=
      not_forall.mp (fun hn => ht' (ENNReal.tsum_eq_zero.mpr hn))
    by_cases hz' : Sum.map h f z = .inl t'
    · rw [if_pos hz', mul_one] at hz
      rcases z with x' | b
      · exact ⟨x', hinv x hx x' hz, by simpa using hz'⟩
      · simp at hz'
    · rw [if_neg hz', mul_zero] at hz; exact absurd rfl hz
  have h1 := iterCostLim_sim Dc Da h f Inv Kc (fun t => K * (Ka t + 1)) hK hsim hinv s hs
  refine h1.trans ?_
  rw [Sim.iterCostLim_mul Da (fun t => Ka t + 1) K]
  have h2 := Sim.iterCostLim_add Da Ka (fun _ => 1) (h s)
  have h3 := Sim.iterCost_one_le Da (h s)
  have h4 := iterCostLim_mono_on Da (K := fun t => ∑' t', Da t (.inl t')) (K' := Ka) P hP
    (by rintro t ⟨x, hx, rfl⟩; exact hcont x hx) (h s) ⟨s, hs, rfl⟩
  set X := iterCostLim Da Ka (h s)
  calc K * iterCostLim Da (fun t => Ka t + 1) (h s) ≤ K * (X + (1 + X)) :=
        mul_le_mul_right (h2.trans (add_le_add le_rfl (h3.trans (add_le_add le_rfl h4)))) _
    _ ≤ K * (2 * (X + 1)) := by
        refine mul_le_mul_right ?_ _
        rw [two_mul]
        calc X + (1 + X) = (X + 1) + X := by ring
          _ ≤ (X + 1) + (X + 1) := add_le_add le_rfl le_self_add
    _ = 2 * K * (X + 1) := by ring

/-- `Sim.iter` with the continuation bound only at the images of invariant states. -/
theorem Sim.iter_on {σ τ α β : Type} (b₁ : σ → Rand (σ ⊕ α)) (b₂ : τ → Rand (τ ⊕ β)) (h : σ → τ) (f : α → β)
    (Inv : σ → Prop) (K : ℝ≥0∞)
    (hstep : ∀ s, Inv s → Sim (b₁ s) (Sum.map h f) (b₂ (h s)) K e)
    (hinv : ∀ s, Inv s → ∀ s', (b₁ s).dist (.inl s') ≠ 0 → Inv s')
    (hcont : ∀ s, Inv s → ∑' t', (b₂ (h s)).dist (.inl t') ≤ (b₂ (h s)).cost e) :
    ∀ s, Inv s → Sim (Rand.iter s b₁) f (Rand.iter (h s) b₂) (2 * K) e := by
  intro s hs
  have hsim : ∀ x, Inv x → ∀ H : τ ⊕ β → ℝ≥0∞,
      ∑' z, (fun s z => (b₁ s).dist z) x z * H (Sum.map h f z) = ∑' w, (fun t z => (b₂ t).dist z) (h x) w * H w :=
    fun x hx H => (hstep x hx).1 H
  refine ⟨fun G => ?_, ?_⟩
  · have key := iterLim_sim (fun s z => (b₁ s).dist z) (fun t z => (b₂ t).dist z) h f Inv hsim hinv s hs G
    have e1 : ∀ a, (Rand.iter s b₁).dist a = iterLim (fun s z => (b₁ s).dist z) s a := fun a => dist_iter s b₁ a
    have e2 : ∀ b, (Rand.iter (h s) b₂).dist b = iterLim (fun t z => (b₂ t).dist z) (h s) b :=
      fun b => dist_iter (h s) b₂ b
    calc ∑' a, (Rand.iter s b₁).dist a * G (f a)
        = ∑' a, iterLim (fun s z => (b₁ s).dist z) s a * G (f a) := tsum_congr fun a => by rw [e1 a]
      _ = ∑' b, iterLim (fun t z => (b₂ t).dist z) (h s) b * G b := key
      _ = ∑' b, (Rand.iter (h s) b₂).dist b * G b := tsum_congr fun b => by rw [e2 b]
  · have e1 : (Rand.iter s b₁).cost 0 = iterCostLim (fun s z => (b₁ s).dist z) (fun s => (b₁ s).cost 0) s := by
      unfold iterCostLim; exact cost_iter 0 s b₁
    have e2 : (Rand.iter (h s) b₂).cost e =
        iterCostLim (fun t z => (b₂ t).dist z) (fun t => (b₂ t).cost e) (h s) := by
      unfold iterCostLim; exact cost_iter e (h s) b₂
    rw [e1, e2]
    exact iterCost_dom_on (fun s z => (b₁ s).dist z) (fun t z => (b₂ t).dist z) (fun s => (b₁ s).cost 0)
      (fun t => (b₂ t).cost e) h f Inv K (fun x hx => (hstep x hx).2) hsim hinv hcont s hs

/-- `dist_delay_inl_le` at one state. -/
theorem dist_delay_inl_le_at {S β : Type} (body : S → Rand (S ⊕ β)) (e : ℕ) (t : S ⊕ β)
    (hcost : ∀ s, t = .inl s → 1 ≤ (body s).cost e) :
    ∑' t', (delayBody body t).dist (.inl t') ≤ (delayBody body t).cost e := by
  classical
  cases t with
  | inl s =>
    simp only [delayBody]
    rw [cost_map]
    refine le_trans ?_ (hcost s rfl)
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

/-- **Iterations under an invariant**: `Impl.iter` with the round hypotheses only on an invariant set. -/
theorem Impl.iter_inv {S T α β : Type} (b₁ : S → Rand (S ⊕ α)) (b₂ : T → Rand (T ⊕ β)) (F : T → S) (F' : β → α)
    (fi : S → T) (fi' : α → β) (hfi' : ∀ c, fi' (F' c) = c) (K : ℝ≥0∞)
    (P : T → Prop) (hfi : ∀ t, P t → fi (F t) = t) (hstep : ∀ t, P t → Impl (b₁ (F t)) (b₂ t) (Sum.map F F') K e)
    (hpres : ∀ t t', P t → (b₂ t).dist (.inl t') ≠ 0 → P t')
    (hcont : ∀ t, P t → ∑' t', (b₂ t).dist (.inl t') ≤ (b₂ t).cost e) (t₀ : T) (ht₀ : P t₀) :
    Impl (Rand.iter (F t₀) b₁) (Rand.iter t₀ b₂) F' (2 * K) e := by
  let Inv : S → Prop := fun s => ∃ t, P t ∧ s = F t
  have hsim : ∀ s, Inv s → Sim (b₁ s) (Sum.map fi fi') (b₂ (fi s)) K e := by
    rintro s ⟨t, ht, rfl⟩
    refine ⟨fun G => ?_, by rw [hfi t ht]; exact (hstep t ht).2⟩
    rw [(hstep t ht).1 (fun z => G (Sum.map fi fi' z)), hfi t ht]
    refine tsum_congr fun w => ?_
    by_cases hw : (b₂ t).dist w = 0
    · rw [hw, zero_mul, zero_mul]
    rcases w with w | w
    · simp [hfi w (hpres t w ht hw)]
    · simp [hfi']
  have hinv : ∀ s, Inv s → ∀ s', (b₁ s).dist (.inl s') ≠ 0 → Inv s' := by
    rintro s ⟨t, ht, rfl⟩ s' hs'
    obtain ⟨w, hw0, hw⟩ := (hstep t ht).supp hs'
    rcases w with w | w
    · exact ⟨w, hpres t w ht hw0, by simpa using hw⟩
    · simp at hw
  have h := Sim.iter_on b₁ b₂ fi fi' Inv K hsim hinv
    (by rintro s ⟨t, ht, rfl⟩; rw [hfi t ht]; exact hcont t ht) (F t₀) ⟨t₀, ht₀, rfl⟩
  rw [hfi t₀ ht₀] at h
  refine Sim.toImpl h F' fun a ha => ?_
  have hsupp := iterLim_supp (fun s z => (b₁ s).dist z) Inv (fun y => ∃ c, y = F' c) (by
    rintro x ⟨t, ht, rfl⟩ z hz
    obtain ⟨w, hw0, hw⟩ := (hstep t ht).supp hz
    subst hw
    rcases w with w | w
    · exact ⟨w, hpres t w ht hw0, rfl⟩
    · exact ⟨w, rfl⟩) (F t₀) ⟨t₀, ht₀, rfl⟩ a (by rwa [dist_iter] at ha)
  obtain ⟨c, rfl⟩ := hsupp
  rw [hfi']

/-- **A loop against an iteration under an invariant** (law and a cost bound with a fixed exit overhead). -/
theorem RS.impl_loop_inv {S β : Type} (k b₀ : ℕ) (c : LE a) (p : RS a) (body : S → Rand (S ⊕ β))
    (Inv : S → Prop) (hpres : ∀ s s', Inv s → (body s).dist (.inl s') ≠ 0 → Inv s')
    (E : S → Fin a → ℕ) (Eout : β → Fin a → ℕ) (dE : (Fin a → ℕ) → S) (hdE : ∀ s, Inv s → dE (E s) = s)
    (dOut : (Fin a → ℕ) → β) (hdOut : ∀ b, dOut (Eout b) = b)
    (hcE : ∀ s, c.eval (E s) ≠ 0) (hcOut : ∀ b, c.eval (Eout b) = 0) (K K₀ K₁ : ℝ≥0∞)
    (hstep : ∀ s, Inv s → Impl (Rand.bind (p.den k b₀ (E s)) fun σ' =>
      Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ') (body s) (Sum.elim E Eout) K e)
    (hov : ∀ s, Inv s → (2 * opc k (bitsE b₀ c (E s)) : ℝ≥0∞) ≤ K₀ * ((body s).cost e + 1))
    (hovOut : ∀ b, (2 * opc k (bitsE b₀ c (Eout b)) : ℝ≥0∞) ≤ K₁)
    (hcost : ∀ s, Inv s → 1 ≤ (body s).cost e) (s₀ : S) (hs₀ : Inv s₀) :
    Impl (Rand.iter (E s₀) (loopBodyD k b₀ c (p.den k b₀))) (Rand.iter s₀ body) Eout
      (2 * (K + K₀ + K₁)) e := by
  classical
  let F : S ⊕ β → Fin a → ℕ := Sum.elim E Eout
  let fi : (Fin a → ℕ) → S ⊕ β := fun σ => if c.eval σ ≠ 0 then .inl (dE σ) else .inr (dOut σ)
  let RP : S ⊕ β → Prop := Sum.elim Inv (fun _ => True)
  have hfi : ∀ x, RP x → fi (F x) = x := by
    intro x hx
    rcases x with s | b
    · simp [fi, F, hcE s, hdE s hx]
    · simp [fi, F, hcOut b, hdOut]
  have hin : ∀ s, Inv s → Impl (loopBodyD k b₀ c (p.den k b₀) (E s)) (delayBody body (.inl s)) (Sum.map F Eout)
      (K + K₀ + K₁) e := by
    intro s hs
    unfold loopBodyD
    rw [if_pos (hcE s)]
    refine ⟨fun G => ?_, ?_⟩
    · rw [tsum_work, delayBody, tsum_rmap, tsum_rmap]
      rw [(hstep s hs).1 (fun z => G (.inl z))]
      refine tsum_congr fun w => ?_
      rcases w with w | w <;> rfl
    · rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, delayBody, cost_map, cost_map]
      simp only [zero_add, one_pow, mul_one]
      calc ((2 * opc k (bitsE b₀ c (E s)) : ℕ) : ℝ≥0∞) + (Rand.bind (p.den k b₀ (E s)) fun σ' =>
            Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ').cost 0
          ≤ K₀ * ((body s).cost e + 1) + K * ((body s).cost e + 1) := by
            gcongr
            · exact_mod_cast hov s hs
            · exact (hstep s hs).2
        _ ≤ (K + K₀ + K₁) * ((body s).cost e + 1) := by
            rw [add_mul, add_mul, add_comm (K * _)]
            exact le_self_add
  have hout : ∀ b, Impl (loopBodyD k b₀ c (p.den k b₀) (Eout b)) (delayBody body (.inr b)) (Sum.map F Eout)
      (K + K₀ + K₁) e := by
    intro b
    unfold loopBodyD
    rw [if_neg (by simp [hcOut b])]
    refine ⟨fun G => by rw [tsum_work, delayBody, tsum_rpure, tsum_rpure]; rfl, ?_⟩
    rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, delayBody, cost_pure, cost_pure]
    simp only [zero_add, one_pow, mul_one, add_zero]
    calc ((2 * opc k (bitsE b₀ c (Eout b)) : ℕ) : ℝ≥0∞) ≤ K₁ := by exact_mod_cast hovOut b
      _ ≤ K + K₀ + K₁ := le_add_self
  have hstep' : ∀ x : S ⊕ β, RP x → Impl (loopBodyD k b₀ c (p.den k b₀) (F x)) (delayBody body x)
      (Sum.map F Eout) (K + K₀ + K₁) e := fun x hx => match x, hx with
    | .inl s, hs => hin s hs
    | .inr b, _ => hout b
  have hpres' : ∀ x x', RP x → (delayBody body x).dist (.inl x') ≠ 0 → RP x' := by
    intro x x' hx hd
    rcases x with s | b
    · rcases x' with s' | b'
      · refine hpres s s' hx ?_
        have := Rand.map_dist_injective (Sum.inl : S ⊕ β → (S ⊕ β) ⊕ β) Sum.inl_injective (body s) (.inl s')
        simp only [delayBody] at hd
        rwa [this] at hd
      · trivial
    · exfalso; apply hd; simp only [delayBody]; exact dist_pure_ne Sum.inr_ne_inl
  have h := Impl.iter_inv (loopBodyD k b₀ c (p.den k b₀)) (delayBody body) F Eout fi dOut hdOut _ RP hfi hstep'
    hpres' (fun x hx => dist_delay_inl_le_at body e x (fun s hxs => by subst hxs; exact hcost s hx)) (.inl s₀) hs₀
  change Impl (Rand.iter (E s₀) _) _ _ _ _ at h
  refine ⟨fun G => ?_, ?_⟩
  · rw [h.1 G]
    exact tsum_congr fun b => by rw [dist_iter_delay]
  · rw [← cost_iter_delay body e s₀]; exact h.2

end Loop

end

end RM

end RegularSampling
