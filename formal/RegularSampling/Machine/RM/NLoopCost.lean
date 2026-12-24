/-
  M5: the cost of a random LOOP loop against an iteration, with the final (failing) test charged additively.

  `RS.loop_cost_le`: under the hypotheses of `RS.impl_loop`, but with the exit overhead `K₁` allowed to depend on the
  exit state's size, the loop costs at most `2 (K + K₀) (cost of iter s₀ body + 1) + K₁`. The exit test happens once,
  so it is paid additively rather than through the multiplicative constant.
-/
import RegularSampling.Machine.RM.NCost

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-- A cost function that is nonzero only at states that surely terminate in one step costs at most its bound. -/
theorem iterCostLim_exit_le {σ α : Type} (D : σ → σ ⊕ α → ℝ≥0∞) (Kx : σ → ℝ≥0∞) (X : σ → Prop) (K₁ : ℝ≥0∞)
    (hmass : ∀ s, ∑' x, D s x ≤ 1) (hX : ∀ s, X s → ∀ s', D s (.inl s') = 0)
    (hK : ∀ s, Kx s ≤ K₁) (hK0 : ∀ s, ¬ X s → Kx s = 0) : ∀ s, iterCostLim D Kx s ≤ K₁ := by
  intro s
  unfold iterCostLim
  refine iterCost_le_of_super D Kx (fun _ => K₁) (fun t => ?_) s
  rw [costOp]
  by_cases ht : X t
  · have : ∑' x, D t x * Sum.elim (fun _ => K₁) (fun _ => 0) x = 0 := by
      refine ENNReal.tsum_eq_zero.2 fun x => ?_
      rcases x with t' | b
      · simp [hX t ht t']
      · simp
    rw [this, add_zero]; exact hK t
  · rw [hK0 t ht, zero_add]
    calc ∑' x, D t x * Sum.elim (fun _ => K₁) (fun _ => 0) x ≤ ∑' x, D t x * K₁ := by
          gcongr with x; rcases x with t' | b <;> simp
      _ = (∑' x, D t x) * K₁ := ENNReal.tsum_mul_right
      _ ≤ 1 * K₁ := by gcongr; exact hmass t
      _ = K₁ := one_mul _

section Loop

variable {a : ℕ} {e : ℕ}

/-- **The cost of a loop against an iteration**, with the exit overhead paid additively; the exit overhead need
only be bounded on outputs the body can produce (`Pout`). -/
theorem RS.loop_cost_le' {S β : Type} (k b₀ : ℕ) (c : LE a) (p : RS a) (body : S → Rand (S ⊕ β))
    (E : S → Fin a → ℕ) (Eout : β → Fin a → ℕ) (dE : (Fin a → ℕ) → S) (hdE : ∀ s, dE (E s) = s)
    (dOut : (Fin a → ℕ) → β) (hdOut : ∀ b, dOut (Eout b) = b)
    (hcE : ∀ s, c.eval (E s) ≠ 0) (hcOut : ∀ b, c.eval (Eout b) = 0) (K K₀ K₁ : ℝ≥0∞)
    (hstep : ∀ s, Impl (Rand.bind (p.den k b₀ (E s)) fun σ' => Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ =>
      Rand.pure σ') (body s) (Sum.elim E Eout) K e)
    (hov : ∀ s, (2 * opc k (bitsE b₀ c (E s)) : ℝ≥0∞) ≤ K₀ * ((body s).cost e + 1))
    (Pout : β → Prop) (hPout : ∀ s b, (body s).dist (.inr b) ≠ 0 → Pout b)
    (hovOut : ∀ b, Pout b → (2 * opc k (bitsE b₀ c (Eout b)) : ℝ≥0∞) ≤ K₁)
    (hcost : ∀ s, 1 ≤ (body s).cost e) (s₀ : S) :
    (Rand.iter (E s₀) (loopBodyD k b₀ c (p.den k b₀))).cost 0 ≤
      2 * (K + K₀) * ((Rand.iter s₀ body).cost e + 1) + K₁ := by
  classical
  let F : S ⊕ β → Fin a → ℕ := Sum.elim E Eout
  let fi : (Fin a → ℕ) → S ⊕ β := fun σ => if c.eval σ ≠ 0 then .inl (dE σ) else .inr (dOut σ)
  have hfi : ∀ x, fi (F x) = x := by
    intro x
    rcases x with s | b
    · simp [fi, F, hcE s, hdE]
    · simp [fi, F, hcOut b, hdOut]
  -- law-only steps (for the simulation of the delayed iteration)
  have hlaw := fun x => (show Impl (loopBodyD k b₀ c (p.den k b₀) (F x)) (delayBody body x) (Sum.map F Eout) ⊤ e by
    rcases x with s | b
    · refine Impl.top_of_law fun G => ?_
      simp only [F, Sum.elim_inl]
      unfold loopBodyD
      rw [if_pos (hcE s), tsum_work, delayBody, tsum_rmap, tsum_rmap, (hstep s).1 (fun z => G (.inl z))]
      refine tsum_congr fun w => ?_
      rcases w with w | w <;> rfl
    · refine Impl.top_of_law fun G => ?_
      simp only [F, Sum.elim_inr]
      unfold loopBodyD
      rw [if_neg (by simp [hcOut b]), tsum_work, delayBody, tsum_rpure, tsum_rpure]
      rfl)
  set Dc : (Fin a → ℕ) → (Fin a → ℕ) ⊕ (Fin a → ℕ) → ℝ≥0∞ := fun σ x => (loopBodyD k b₀ c (p.den k b₀) σ).dist x
  set Kc : (Fin a → ℕ) → ℝ≥0∞ := fun σ => (loopBodyD k b₀ c (p.den k b₀) σ).cost 0
  set Da : S ⊕ β → (S ⊕ β) ⊕ β → ℝ≥0∞ := fun x z => (delayBody body x).dist z
  set Ka : S ⊕ β → ℝ≥0∞ := fun x => (delayBody body x).cost e
  let RP : S ⊕ β → Prop := Sum.elim (fun _ => True) Pout
  let Reach : (Fin a → ℕ) → Prop := fun σ => ∃ x, RP x ∧ σ = F x
  have hsim : ∀ σ, Reach σ → ∀ H : (S ⊕ β) ⊕ β → ℝ≥0∞,
      ∑' z, Dc σ z * H (Sum.map fi dOut z) = ∑' w, Da (fi σ) w * H w := by
    rintro σ ⟨x, -, rfl⟩ H
    simp only [Dc, Da]
    rw [(hlaw x).1 (fun z => H (Sum.map fi dOut z)), hfi]
    refine tsum_congr fun w => ?_
    rcases w with w | w <;> simp [hfi, hdOut]
  have hinv : ∀ σ, Reach σ → ∀ σ', Dc σ (.inl σ') ≠ 0 → Reach σ' := by
    rintro σ ⟨x, hx, rfl⟩ σ' hσ'
    obtain ⟨w, hw0, hw⟩ := (hlaw x).supp hσ'
    rcases w with w | w
    · refine ⟨w, ?_, by simpa using hw⟩
      rcases x with s | b
      · rcases w with s' | b'
        · trivial
        · refine hPout s b' ?_
          have : (Rand.map Sum.inl (body s) : Rand ((S ⊕ β) ⊕ β)).dist (.inl (.inr b')) = (body s).dist (.inr b') := by
            rw [dist_map_eq]; simp
          rw [delayBody, this] at hw0; exact hw0
      · exfalso; apply hw0; rw [delayBody]; exact dist_pure_ne (by simp)
    · simp at hw
  -- split the cost into continuing and exit parts
  let Kcont : (Fin a → ℕ) → ℝ≥0∞ := fun σ => if c.eval σ ≠ 0 then Kc σ else 0
  let Kexit : (Fin a → ℕ) → ℝ≥0∞ := fun σ => if (∃ b, Pout b ∧ σ = Eout b) then Kc σ else 0
  have hsplit : iterCostLim Dc Kc (E s₀) ≤ iterCostLim Dc (fun σ => Kcont σ + Kexit σ) (E s₀) := by
    have := iterCostLim_sim Dc Dc id id Reach Kc (fun σ => Kcont σ + Kexit σ) (fun σ hσ => by
        obtain ⟨x, hx, rfl⟩ := hσ
        rcases x with s | b
        · simp [Kcont, F, hcE s]
        · have : ∃ b', Pout b' ∧ id (Eout b) = Eout b' := ⟨b, hx, rfl⟩
          simp only [Kcont, Kexit, F, Sum.elim_inr, id, hcOut b, ne_eq, not_true_eq_false, if_false, zero_add] at this ⊢
          rw [if_pos this])
      (fun σ _ H => by simp) hinv (E s₀) ⟨.inl s₀, trivial, rfl⟩
    simpa using this
  have hexit : iterCostLim Dc Kexit (E s₀) ≤ K₁ := by
    refine iterCostLim_exit_le Dc Kexit (fun σ => c.eval σ = 0) K₁ (fun σ => tsum_dist_le_one _)
      (fun σ hσ σ' => loopBodyD_inl_exit k b₀ c _ σ σ' hσ) (fun σ => ?_) (fun σ hσ => ?_) (E s₀)
    · simp only [Kexit]
      split_ifs with h
      · obtain ⟨b, hb, rfl⟩ := h
        simp only [Kc, loopBodyD_cost, hcOut b, ne_eq, not_true_eq_false, if_false, add_zero]
        exact_mod_cast hovOut b hb
      · exact zero_le
    · simp only [Kexit]
      rw [if_neg]
      rintro ⟨b, -, rfl⟩
      exact hσ (hcOut b)
  have hcont := Sim.iterCost_dom Dc Da Kcont Ka fi dOut Reach (K + K₀) (fun σ hσ => by
      obtain ⟨x, -, rfl⟩ := hσ
      rcases x with s | b
      · have hfiE : fi (E s) = .inl s := hfi (.inl s)
        show Kcont (E s) ≤ (K + K₀) * (Ka (fi (E s)) + 1)
        rw [hfiE]
        simp only [Kcont, if_pos (hcE s), Kc, Ka, delayBody, cost_map]
        rw [loopBodyD_cost, if_pos (hcE s)]
        have hb := (hstep s).2
        rw [cost_bind] at hb
        have e1 : ∀ σ', (Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ').cost 0 =
            (condC k b₀ c σ' : ℝ≥0∞) := by
          intro σ'; rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_pure]; simp
        simp only [e1] at hb
        calc ((2 * opc k (bitsE b₀ c (E s)) : ℕ) : ℝ≥0∞) + ((p.den k b₀ (E s)).cost 0 +
              ∑' σ', (p.den k b₀ (E s)).dist σ' * (condC k b₀ c σ' : ℝ≥0∞))
            ≤ K₀ * ((body s).cost e + 1) + K * ((body s).cost e + 1) := by
              gcongr
              exact_mod_cast hov s
          _ = (K + K₀) * ((body s).cost e + 1) := by ring
      · simp [Kcont, F, hcOut b])
    hsim hinv (dist_delay_inl_le body e hcost) (E s₀) ⟨.inl s₀, trivial, rfl⟩
  have hc0 : (Rand.iter (E s₀) (loopBodyD k b₀ c (p.den k b₀))).cost 0 = iterCostLim Dc Kc (E s₀) := by
    unfold iterCostLim; exact cost_iter 0 _ _
  have hca : iterCostLim Da Ka (fi (E s₀)) = (Rand.iter s₀ body).cost e := by
    have : fi (E s₀) = .inl s₀ := hfi (.inl s₀)
    rw [this, ← cost_iter_delay body e s₀]
    unfold iterCostLim; exact (cost_iter e _ _).symm
  rw [hc0]
  calc iterCostLim Dc Kc (E s₀) ≤ iterCostLim Dc Kcont (E s₀) + iterCostLim Dc Kexit (E s₀) :=
        hsplit.trans (Sim.iterCostLim_add Dc Kcont Kexit (E s₀))
    _ ≤ 2 * (K + K₀) * (iterCostLim Da Ka (fi (E s₀)) + 1) + K₁ := add_le_add hcont hexit
    _ = _ := by rw [hca]

/-- **The cost of a loop against an iteration**, with the exit test paid by the round that exits: the exit
overhead at `Eout b` is bounded by `K₂` times the cost of any round that can produce `b`. -/
theorem RS.loop_cost_le_x {S β : Type} (k b₀ : ℕ) (c : LE a) (p : RS a) (body : S → Rand (S ⊕ β))
    (E : S → Fin a → ℕ) (Eout : β → Fin a → ℕ) (dE : (Fin a → ℕ) → S) (hdE : ∀ s, dE (E s) = s)
    (dOut : (Fin a → ℕ) → β) (hdOut : ∀ b, dOut (Eout b) = b)
    (hcE : ∀ s, c.eval (E s) ≠ 0) (hcOut : ∀ b, c.eval (Eout b) = 0) (K K₀ : ℝ≥0∞)
    (hstep : ∀ s, Impl (Rand.bind (p.den k b₀ (E s)) fun σ' => Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ =>
      Rand.pure σ') (body s) (Sum.elim E Eout) K e)
    (hov : ∀ s, (2 * opc k (bitsE b₀ c (E s)) : ℝ≥0∞) ≤ K₀ * ((body s).cost e + 1))
    (K₂ : ℝ≥0∞) (hovX : ∀ s b, (body s).dist (.inr b) ≠ 0 →
      (2 * opc k (bitsE b₀ c (Eout b)) : ℝ≥0∞) ≤ K₂ * ((body s).cost e + 1))
    (hcost : ∀ s, 1 ≤ (body s).cost e) (s₀ : S) :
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
  have hlaw := fun x => (show Impl (loopBodyD k b₀ c (p.den k b₀) (F x)) (delayBody body x) (Sum.map F Eout) ⊤ e by
    rcases x with s | b
    · refine Impl.top_of_law fun G => ?_
      simp only [F, Sum.elim_inl]
      unfold loopBodyD
      rw [if_pos (hcE s), tsum_work, delayBody, tsum_rmap, tsum_rmap, (hstep s).1 (fun z => G (.inl z))]
      refine tsum_congr fun w => ?_
      rcases w with w | w <;> rfl
    · refine Impl.top_of_law fun G => ?_
      simp only [F, Sum.elim_inr]
      unfold loopBodyD
      rw [if_neg (by simp [hcOut b]), tsum_work, delayBody, tsum_rpure, tsum_rpure]
      rfl)
  set Dc : (Fin a → ℕ) → (Fin a → ℕ) ⊕ (Fin a → ℕ) → ℝ≥0∞ := fun σ x => (loopBodyD k b₀ c (p.den k b₀) σ).dist x
  set Kc : (Fin a → ℕ) → ℝ≥0∞ := fun σ => (loopBodyD k b₀ c (p.den k b₀) σ).cost 0
  set Da : S ⊕ β → (S ⊕ β) ⊕ β → ℝ≥0∞ := fun x z => (delayBody body x).dist z
  set Ka : S ⊕ β → ℝ≥0∞ := fun x => (delayBody body x).cost e
  let RP : S ⊕ β → Prop := fun _ => True
  let Reach : (Fin a → ℕ) → Prop := fun σ => ∃ x, RP x ∧ σ = F x
  have hsim : ∀ σ, Reach σ → ∀ H : (S ⊕ β) ⊕ β → ℝ≥0∞,
      ∑' z, Dc σ z * H (Sum.map fi dOut z) = ∑' w, Da (fi σ) w * H w := by
    rintro σ ⟨x, -, rfl⟩ H
    simp only [Dc, Da]
    rw [(hlaw x).1 (fun z => H (Sum.map fi dOut z)), hfi]
    refine tsum_congr fun w => ?_
    rcases w with w | w <;> simp [hfi, hdOut]
  have hinv : ∀ σ, Reach σ → ∀ σ', Dc σ (.inl σ') ≠ 0 → Reach σ' := by
    rintro σ ⟨x, hx, rfl⟩ σ' hσ'
    obtain ⟨w, -, hw⟩ := (hlaw x).supp hσ'
    rcases w with w | w
    · exact ⟨w, trivial, by simpa using hw⟩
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
      (fun σ _ H => by simp) hinv (E s₀) ⟨.inl s₀, trivial, rfl⟩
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
      obtain ⟨x, -, rfl⟩ := hσ
      rcases x with s | b
      · have hfiE : fi (E s) = .inl s := hfi (.inl s)
        show Kn (E s) ≤ (K + K₀ + K₂) * (Ka (fi (E s)) + 1)
        rw [hfiE]
        have hA : Kcont (E s) ≤ (K + K₀) * (Ka (.inl s) + 1) := by
          simp only [Kcont, if_pos (hcE s), Kc, Ka, delayBody, cost_map]
          rw [loopBodyD_cost, if_pos (hcE s)]
          have hb := (hstep s).2
          rw [cost_bind] at hb
          have e1 : ∀ σ', (Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ').cost 0 =
              (condC k b₀ c σ' : ℝ≥0∞) := by
            intro σ'; rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_pure]; simp
          simp only [e1] at hb
          calc ((2 * opc k (bitsE b₀ c (E s)) : ℕ) : ℝ≥0∞) + ((p.den k b₀ (E s)).cost 0 +
                ∑' σ', (p.den k b₀ (E s)).dist σ' * (condC k b₀ c σ' : ℝ≥0∞))
              ≤ K₀ * ((body s).cost e + 1) + K * ((body s).cost e + 1) := by
                gcongr
                exact_mod_cast hov s
            _ = (K + K₀) * ((body s).cost e + 1) := by ring
        have hB : ∑' x, Dc (E s) x * Sum.elim Kexit (fun _ => 0) x ≤ K₂ * (Ka (.inl s) + 1) := by
          have e2 : ∑' x, Dc (E s) x * Sum.elim Kexit (fun _ => 0) x =
              ∑' σ', (Rand.bind (p.den k b₀ (E s)) fun σ' => Rand.bind (Rand.work (condC k b₀ c σ') 0)
                fun _ => Rand.pure σ').dist σ' * Kexit σ' := by
            simp only [Dc]
            unfold loopBodyD
            rw [if_pos (hcE s), tsum_work, tsum_rmap]
            rfl
          rw [e2, (hstep s).1 Kexit]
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
          refine tsum_le_of_supp' _ _ _ fun y hy => ?_
          rcases y with s' | b
          · simp
          · simp only [Sum.elim_inr]; exact_mod_cast hovX s b hy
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
    hsim hinv (dist_delay_inl_le body e hcost) (E s₀) ⟨.inl s₀, trivial, rfl⟩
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

/-- **The cost of a loop against an iteration**, with the exit overhead paid additively. -/
theorem RS.loop_cost_le {S β : Type} (k b₀ : ℕ) (c : LE a) (p : RS a) (body : S → Rand (S ⊕ β))
    (E : S → Fin a → ℕ) (Eout : β → Fin a → ℕ) (dE : (Fin a → ℕ) → S) (hdE : ∀ s, dE (E s) = s)
    (dOut : (Fin a → ℕ) → β) (hdOut : ∀ b, dOut (Eout b) = b)
    (hcE : ∀ s, c.eval (E s) ≠ 0) (hcOut : ∀ b, c.eval (Eout b) = 0) (K K₀ K₁ : ℝ≥0∞)
    (hstep : ∀ s, Impl (Rand.bind (p.den k b₀ (E s)) fun σ' => Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ =>
      Rand.pure σ') (body s) (Sum.elim E Eout) K e)
    (hov : ∀ s, (2 * opc k (bitsE b₀ c (E s)) : ℝ≥0∞) ≤ K₀ * ((body s).cost e + 1))
    (hovOut : ∀ b, (2 * opc k (bitsE b₀ c (Eout b)) : ℝ≥0∞) ≤ K₁)
    (hcost : ∀ s, 1 ≤ (body s).cost e) (s₀ : S) :
    (Rand.iter (E s₀) (loopBodyD k b₀ c (p.den k b₀))).cost 0 ≤
      2 * (K + K₀) * ((Rand.iter s₀ body).cost e + 1) + K₁ :=
  RS.loop_cost_le' k b₀ c p body E Eout dE hdE dOut hdOut hcE hcOut K K₀ K₁ hstep hov (fun _ => True)
    (fun _ _ _ => trivial) (fun b _ => hovOut b) hcost s₀

end Loop

end

end RM

end RegularSampling
