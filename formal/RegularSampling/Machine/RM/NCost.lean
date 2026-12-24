/-
  M5: cost bounds and supports for the meanings of random LOOP programs.

  Laws are proved compositionally with `Impl … ⊤` (no cost obligations); costs are bounded separately, block by
  block, and the two are combined with `Impl.of_top`. Loops with a decreasing rank cost at most `(rank + 1) · C`
  (`RS.cost_loop_le`).
-/
import RegularSampling.Machine.RM.NImpl
import RegularSampling.Prob.Chain

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

namespace Impl

variable {α β γ : Type} {e : ℕ}

/-- A law-only implementation. -/
theorem top_of_law {p : Rand α} {q : Rand β} {F : β → α}
    (h : ∀ G : α → ℝ≥0∞, ∑' a, p.dist a * G a = ∑' b, q.dist b * G (F b)) : Impl p q F ⊤ e :=
  ⟨h, by rw [ENNReal.top_mul (by simp)]; exact le_top⟩

/-- A law-only implementation with a cost bound. -/
theorem of_top {p : Rand α} {q : Rand β} {F : β → α} (h : Impl p q F ⊤ e) {K : ℝ≥0∞}
    (hc : p.cost 0 ≤ K * (q.cost e + 1)) : Impl p q F K e := ⟨h.1, hc⟩

end Impl

/-- The mass of a `Rand` program is at most one. -/
theorem tsum_dist_le_one {α : Type} (p : Rand α) : ∑' a, p.dist a ≤ 1 := by
  have := Sim.mass_le p; simpa using this

/-- A sum weighted by a law, bounded on the support. -/
theorem tsum_le_of_supp' {α : Type} (p : Rand α) (f : α → ℝ≥0∞) (C : ℝ≥0∞) (h : ∀ a, p.dist a ≠ 0 → f a ≤ C) :
    ∑' a, p.dist a * f a ≤ C := by
  calc ∑' a, p.dist a * f a ≤ ∑' a, p.dist a * C := tsum_le_supp _ _ _ h
    _ = (∑' a, p.dist a) * C := ENNReal.tsum_mul_right
    _ ≤ 1 * C := by gcongr; exact tsum_dist_le_one p
    _ = C := one_mul C

/-- **Unfolding an iteration** (law): one step, then the iteration again or the result. -/
theorem tsum_iter_unfold {S α : Type} (f : S → Rand (S ⊕ α)) (s : S) (G : α → ℝ≥0∞) :
    ∑' y, (Rand.iter s f).dist y * G y =
      ∑' x, (f s).dist x * Sum.elim (fun s' => ∑' y, (Rand.iter s' f).dist y * G y) G x := by
  classical
  set D : S → S ⊕ α → ℝ≥0∞ := fun s x => (f s).dist x with hD
  have hd : ∀ s y, (Rand.iter s f).dist y = iterLim D s y := by intro s y; rw [dist_iter]; rfl
  simp_rw [hd]
  have e : ∀ y, iterLim D s y * G y =
      ∑' z, D s z * (Sum.elim (fun s' => iterLim D s' y) (dl y) z * G y) := by
    intro y
    rw [iterLim_fix, stepOp_eq, ← ENNReal.tsum_mul_right]
    simp only [mul_assoc]
  rw [tsum_congr e, ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  congr 1
  cases z with
  | inl s' => rfl
  | inr b => simp only [Sum.elim_inr]; exact tsum_dl b G

section Den

variable {a : ℕ}

theorem RS.cost_det (k b₀ : ℕ) (s : LS a) (σ : Fin a → ℕ) :
    ((RS.det s).den k b₀ σ).cost 0 = (s.steps σ * opc k (bitsS b₀ s σ) : ℕ) := by
  rw [RS.den, cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_pure]
  simp

theorem RS.dist_det (k b₀ : ℕ) (s : LS a) (σ σ' : Fin a → ℕ) (h : ((RS.det s).den k b₀ σ).dist σ' ≠ 0) :
    σ' = s.exec σ := by
  rw [RS.den] at h
  obtain ⟨u, -, hu⟩ := ACode.dist_bind_ne h
  by_contra hne
  exact hu (dist_pure_ne (Ne.symm hne))

theorem RS.cost_coin (k b₀ : ℕ) (i : Fin a) (σ : Fin a → ℕ) :
    ((RS.coin i).den k b₀ σ).cost 0 = coinC k (max b₀ (msz σ)) + 1 := by
  rw [RS.den, cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_bind, Rand.cost_coin]
  simp [cost_pure]

theorem RS.cost_seq_le (k b₀ : ℕ) (p q : RS a) (σ : Fin a → ℕ) {C : ℝ≥0∞}
    (h : ∀ σ', (p.den k b₀ σ).dist σ' ≠ 0 → (q.den k b₀ σ').cost 0 ≤ C) :
    ((RS.seq p q).den k b₀ σ).cost 0 ≤ (p.den k b₀ σ).cost 0 + C := by
  rw [RS.den, cost_bind]
  exact add_le_add le_rfl (tsum_le_of_supp' (p.den k b₀ σ) (fun σ' => (q.den k b₀ σ').cost 0) C h)

theorem RS.supp_seq (k b₀ : ℕ) (p q : RS a) (σ σ'' : Fin a → ℕ) (h : ((RS.seq p q).den k b₀ σ).dist σ'' ≠ 0) :
    ∃ σ', (p.den k b₀ σ).dist σ' ≠ 0 ∧ (q.den k b₀ σ').dist σ'' ≠ 0 := by
  rw [RS.den] at h
  exact ACode.dist_bind_ne h

/-- The law of one loop iteration at a continuing state. -/
theorem loopBodyD_inl (k b₀ : ℕ) (c : LE a) (P : (Fin a → ℕ) → Rand (Fin a → ℕ)) (σ σ' : Fin a → ℕ)
    (hc : c.eval σ ≠ 0) : (loopBodyD k b₀ c P σ).dist (.inl σ') = (P σ).dist σ' := by
  classical
  unfold loopBodyD
  rw [if_pos hc, dist_bind, tsum_unit, dist_work, one_mul, dist_map_eq]
  rw [tsum_eq_single σ' (fun x hx => by simp [hx])]
  simp only [if_true]
  rw [dist_bind]
  rw [tsum_eq_single σ' (fun y hy => by rw [dist_bind, tsum_unit, dist_work, one_mul, dist_pure_ne hy, mul_zero])]
  rw [dist_bind, tsum_unit, dist_work, one_mul]
  simp [dist_pure]

theorem loopBodyD_inl_exit (k b₀ : ℕ) (c : LE a) (P : (Fin a → ℕ) → Rand (Fin a → ℕ)) (σ σ' : Fin a → ℕ)
    (hc : c.eval σ = 0) : (loopBodyD k b₀ c P σ).dist (.inl σ') = 0 := by
  unfold loopBodyD
  rw [if_neg (by simp [hc]), dist_bind, tsum_unit, dist_work, one_mul, dist_pure_ne (by simp)]

/-- **Unfolding a loop of a random LOOP program** (law). -/
theorem tsum_loopIter (k b₀ : ℕ) (c : LE a) (P : (Fin a → ℕ) → Rand (Fin a → ℕ)) (σ : Fin a → ℕ)
    (G : (Fin a → ℕ) → ℝ≥0∞) :
    ∑' y, (Rand.iter σ (loopBodyD k b₀ c P)).dist y * G y =
      if c.eval σ ≠ 0 then ∑' σ', (P σ).dist σ' * ∑' y, (Rand.iter σ' (loopBodyD k b₀ c P)).dist y * G y
      else G σ := by
  rw [tsum_iter_unfold]
  unfold loopBodyD
  split_ifs with hc
  · rw [tsum_work, tsum_rmap, tsum_bind]
    refine tsum_congr fun σ' => ?_
    rw [tsum_work, tsum_rpure]
    rfl
  · rw [tsum_work, tsum_rpure]
    rfl

/-- The cost of one loop iteration. -/
theorem loopBodyD_cost (k b₀ : ℕ) (c : LE a) (P : (Fin a → ℕ) → Rand (Fin a → ℕ)) (σ : Fin a → ℕ) :
    (loopBodyD k b₀ c P σ).cost 0 = (2 * opc k (bitsE b₀ c σ) : ℕ) +
      if c.eval σ ≠ 0 then (P σ).cost 0 + ∑' σ', (P σ).dist σ' * (condC k b₀ c σ' : ℝ≥0∞) else 0 := by
  unfold loopBodyD
  rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul]
  simp only [zero_add, pow_zero, mul_one]
  congr 1
  split_ifs
  · rw [cost_map, cost_bind]
    congr 1
    refine tsum_congr fun σ' => ?_
    rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_pure]
    simp
  · rw [cost_pure]

/-- **Ranked loops**: if every iteration from an invariant state costs at most `C` (including the tests) and the
body keeps the invariant and decreases the rank, the loop costs at most `(rank + 1) · C`. -/
theorem RS.cost_iter_le (k b₀ : ℕ) (c : LE a) (p : RS a) (I : (Fin a → ℕ) → Prop) (r : (Fin a → ℕ) → ℕ)
    (C : ℝ≥0∞)
    (hcont : ∀ σ, I σ → c.eval σ ≠ 0 → ((2 * opc k (bitsE b₀ c σ) : ℕ) : ℝ≥0∞) + (p.den k b₀ σ).cost 0 +
      ∑' σ', (p.den k b₀ σ).dist σ' * (condC k b₀ c σ' : ℝ≥0∞) ≤ C)
    (hexit : ∀ σ, I σ → c.eval σ = 0 → ((2 * opc k (bitsE b₀ c σ) : ℕ) : ℝ≥0∞) ≤ C)
    (hsupp : ∀ σ, I σ → c.eval σ ≠ 0 → ∀ σ', (p.den k b₀ σ).dist σ' ≠ 0 → I σ' ∧ r σ' < r σ) :
    ∀ σ, I σ → (Rand.iter σ (loopBodyD k b₀ c (p.den k b₀))).cost 0 ≤ (r σ + 1) * C := by
  set D : (Fin a → ℕ) → (Fin a → ℕ) ⊕ (Fin a → ℕ) → ℝ≥0∞ := fun s x => (loopBodyD k b₀ c (p.den k b₀) s).dist x
  set Kc : (Fin a → ℕ) → ℝ≥0∞ := fun s => (loopBodyD k b₀ c (p.den k b₀) s).cost 0
  have hcost : ∀ σ, (Rand.iter σ (loopBodyD k b₀ c (p.den k b₀))).cost 0 = iterCostLim D Kc σ := by
    intro σ; unfold iterCostLim; exact cost_iter 0 σ _
  intro σ
  induction h : r σ using Nat.strong_induction_on generalizing σ with
  | _ n ih =>
    intro hI
    rw [hcost, iterCostLim_fix, costOp]
    by_cases hc : c.eval σ ≠ 0
    · have hK : Kc σ = (2 * opc k (bitsE b₀ c σ) : ℕ) + ((p.den k b₀ σ).cost 0 +
          ∑' σ', (p.den k b₀ σ).dist σ' * (condC k b₀ c σ' : ℝ≥0∞)) := by
        simp only [Kc, loopBodyD_cost, if_pos hc]
      have hsum : ∑' x, D σ x * Sum.elim (iterCostLim D Kc) (fun _ => 0) x ≤ n * C := by
        refine tsum_le_of_supp' (loopBodyD k b₀ c (p.den k b₀) σ) _ _ fun x hx => ?_
        rcases x with σ' | σ'
        · rw [loopBodyD_inl k b₀ c _ σ σ' hc] at hx
          obtain ⟨hI', hr'⟩ := hsupp σ hI hc σ' hx
          simp only [Sum.elim_inl]
          rw [← hcost]
          calc (Rand.iter σ' (loopBodyD k b₀ c (p.den k b₀))).cost 0 ≤ (r σ' + 1) * C :=
                ih (r σ') (h ▸ hr') σ' rfl hI'
            _ ≤ n * C := by gcongr; exact_mod_cast (show r σ' + 1 ≤ n by omega)
        · simp
      calc Kc σ + ∑' x, D σ x * Sum.elim (iterCostLim D Kc) (fun _ => 0) x ≤ C + n * C := by
            refine add_le_add ?_ hsum
            rw [hK, ← add_assoc]; exact hcont σ hI hc
        _ = (n + 1) * C := by ring
    · have hc' : c.eval σ = 0 := by simpa using hc
      have hK : Kc σ = (2 * opc k (bitsE b₀ c σ) : ℕ) := by
        simp only [Kc, loopBodyD_cost, if_neg hc, add_zero]
      have hsum : ∑' x, D σ x * Sum.elim (iterCostLim D Kc) (fun _ => 0) x ≤ 0 := by
        refine tsum_le_of_supp' (loopBodyD k b₀ c (p.den k b₀) σ) _ _ fun x hx => ?_
        rcases x with σ' | σ'
        · exact absurd (loopBodyD_inl_exit k b₀ c _ σ σ' hc') hx
        · simp
      calc Kc σ + ∑' x, D σ x * Sum.elim (iterCostLim D Kc) (fun _ => 0) x ≤ C + 0 :=
            add_le_add (by rw [hK]; exact hexit σ hI hc') hsum
        _ ≤ (n + 1) * C := by rw [add_zero]; exact le_mul_of_one_le_left' (by simp)

end Den

end

end RM

end RegularSampling
