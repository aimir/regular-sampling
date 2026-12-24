/-
  M5, layer F2: the denotations of structured programs (`RM/Code.lean`) in tsum form, and their value and cost
  potentials at entry.
-/
import RegularSampling.Machine.RM.Code
import RegularSampling.Prob.Chain

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

variable {r : ℕ}

theorem tsum_rpure {α : Type} (a : α) (g : α → ℝ≥0∞) : ∑' x, (Rand.pure a).dist x * g x = g a :=
  tsum_dist_pure_mul a g

theorem tsum_bind {α β : Type} (p : Rand α) (k : α → Rand β) (G : β → ℝ≥0∞) :
    ∑' y, (Rand.bind p k).dist y * G y = ∑' x, p.dist x * ∑' y, (k x).dist y * G y := by
  simp_rw [dist_bind, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]

theorem tsum_work {β : Type} (c s : ℕ) (k : Unit → Rand β) (G : β → ℝ≥0∞) :
    ∑' y, (Rand.bind (Rand.work c s) k).dist y * G y = ∑' y, (k ()).dist y * G y := by
  rw [tsum_bind, tsum_unit, dist_work, one_mul]

theorem tsum_coin {β : Type} (k : Bool → Rand β) (G : β → ℝ≥0∞) :
    ∑' y, (Rand.bind Rand.coin k).dist y * G y =
      2⁻¹ * ∑' y, (k false).dist y * G y + 2⁻¹ * ∑' y, (k true).dist y * G y := by
  rw [tsum_bind, tsum_fintype, Fintype.sum_bool, dist_coin, dist_coin, add_comm]

theorem tsum_rmap {α β : Type} (f : α → β) (p : Rand α) (G : β → ℝ≥0∞) :
    ∑' y, (Rand.map f p).dist y * G y = ∑' x, p.dist x * G (f x) := by
  rw [Rand.map, tsum_bind]
  simp_rw [tsum_rpure]

theorem cost_work_one (c s : ℕ) : (Rand.work c s).cost 1 = (c * (s + 1) : ℝ≥0∞) := by
  rw [cost_work]; push_cast; ring

theorem cost_bind_work {β : Type} (s : ℕ) (k : Unit → Rand β) :
    (Rand.bind (Rand.work 1 s) k).cost 1 = (s + 1 : ℝ≥0∞) + (k ()).cost 1 := by
  rw [cost_bind, cost_work_one, tsum_unit, dist_work, one_mul]
  push_cast; ring

namespace Code

theorem tsum_den_op (o : ColOp r) (cols : List (Col r)) (G : List (Col r) → ℝ≥0∞) :
    ∑' y, ((op o).den cols).dist y * G y = G (o.apply cols) := by
  rw [den, tsum_work, tsum_rpure]

theorem tsum_den_rnd (o : Bool → ColOp r) (cols : List (Col r)) (G : List (Col r) → ℝ≥0∞) :
    ∑' y, ((rnd o).den cols).dist y * G y = 2⁻¹ * G ((o false).apply cols) + 2⁻¹ * G ((o true).apply cols) := by
  rw [den, tsum_work, tsum_coin, tsum_rpure, tsum_rpure]

theorem tsum_den_seq (c₁ c₂ : Code r) (cols : List (Col r)) (G : List (Col r) → ℝ≥0∞) :
    ∑' y, ((seq c₁ c₂).den cols).dist y * G y = ∑' x, (c₁.den cols).dist x * ∑' y, (c₂.den x).dist y * G y := by
  rw [den, tsum_bind]

theorem tsum_den_ite (t : ColOp r) (acc : OpSt r → Bool) (c₁ c₂ : Code r) (cols : List (Col r))
    (G : List (Col r) → ℝ≥0∞) :
    ∑' y, ((ite t acc c₁ c₂).den cols).dist y * G y =
      if acc (t.final cols) then ∑' y, (c₁.den (t.apply cols)).dist y * G y
      else ∑' y, (c₂.den (t.apply cols)).dist y * G y := by
  rw [den, tsum_work]
  split_ifs <;> rfl

/-- The one-iteration law of a loop. -/
theorem tsum_den_loop (t : ColOp r) (acc : OpSt r → Bool) (c : Code r) (cols : List (Col r))
    (G : List (Col r) → ℝ≥0∞) :
    ∑' y, ((loop t acc c).den cols).dist y * G y =
      if acc (t.final cols) then ∑' x, (c.den (t.apply cols)).dist x * ∑' y, ((loop t acc c).den x).dist y * G y
      else G (t.apply cols) := by
  have hd : ∀ x y, ((loop t acc c).den x).dist y = iterLim (fun s z => (Rand.bind (Rand.work 1 s.length) fun _ =>
      if acc (t.final s) then Rand.map Sum.inl (c.den (t.apply s)) else Rand.pure (Sum.inr (t.apply s))).dist z) x y := by
    intro x y; rw [den, dist_iter]; rfl
  simp_rw [hd]
  have e : ∀ y, iterLim (fun s z => (Rand.bind (Rand.work 1 s.length) fun _ =>
      if acc (t.final s) then Rand.map Sum.inl (c.den (t.apply s)) else Rand.pure (Sum.inr (t.apply s))).dist z) cols y
      * G y = ∑' w, (Rand.bind (Rand.work 1 cols.length) fun _ =>
      if acc (t.final cols) then Rand.map Sum.inl (c.den (t.apply cols)) else Rand.pure (Sum.inr (t.apply cols))).dist w *
        (Sum.elim (fun s' => iterLim (fun s z => (Rand.bind (Rand.work 1 s.length) fun _ =>
      if acc (t.final s) then Rand.map Sum.inl (c.den (t.apply s)) else Rand.pure (Sum.inr (t.apply s))).dist z) s' y)
          (dl y) w * G y) := by
    intro y
    rw [iterLim_fix, stepOp_eq, ← ENNReal.tsum_mul_right]
    simp only [mul_assoc]
  rw [tsum_congr e, ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left]
  have e2 : ∀ w : List (Col r) ⊕ List (Col r), ∑' y, Sum.elim (fun s' => iterLim (fun s z =>
      (Rand.bind (Rand.work 1 s.length) fun _ => if acc (t.final s) then Rand.map Sum.inl (c.den (t.apply s))
        else Rand.pure (Sum.inr (t.apply s))).dist z) s' y) (dl y) w * G y =
      Sum.elim (fun s' => ∑' y, iterLim (fun s z => (Rand.bind (Rand.work 1 s.length) fun _ =>
        if acc (t.final s) then Rand.map Sum.inl (c.den (t.apply s)) else Rand.pure (Sum.inr (t.apply s))).dist z)
          s' y * G y) G w := by
    intro w
    rcases w with s' | z
    · rfl
    · simp only [Sum.elim_inr]; exact tsum_dl z G
  simp_rw [e2]
  rw [tsum_work]
  split_ifs
  · rw [tsum_rmap]; rfl
  · rw [tsum_rpure]; rfl

theorem cost_den_op (o : ColOp r) (cols : List (Col r)) :
    ((op o).den cols).cost 1 = (cols.length + 1 : ℝ≥0∞) := by
  rw [den, cost_bind_work, cost_pure, add_zero]

theorem cost_den_rnd (o : Bool → ColOp r) (cols : List (Col r)) :
    ((rnd o).den cols).cost 1 = (cols.length + 2 : ℝ≥0∞) := by
  rw [den, cost_bind_work, cost_bind, cost_coin]
  simp only [cost_pure, mul_zero, tsum_zero, add_zero]
  ring

theorem cost_den_seq (c₁ c₂ : Code r) (cols : List (Col r)) :
    ((seq c₁ c₂).den cols).cost 1 = (c₁.den cols).cost 1 + ∑' x, (c₁.den cols).dist x * (c₂.den x).cost 1 := by
  rw [den, cost_bind]

theorem cost_den_ite (t : ColOp r) (acc : OpSt r → Bool) (c₁ c₂ : Code r) (cols : List (Col r)) :
    ((ite t acc c₁ c₂).den cols).cost 1 = (cols.length + 1 : ℝ≥0∞) +
      if acc (t.final cols) then (c₁.den (t.apply cols)).cost 1 else (c₂.den (t.apply cols)).cost 1 := by
  rw [den, cost_bind_work]
  split_ifs <;> rfl

theorem cost_den_loop (t : ColOp r) (acc : OpSt r → Bool) (c : Code r) (cols : List (Col r)) :
    ((loop t acc c).den cols).cost 1 = (cols.length + 1 : ℝ≥0∞) +
      if acc (t.final cols) then (c.den (t.apply cols)).cost 1 +
        ∑' x, (c.den (t.apply cols)).dist x * ((loop t acc c).den x).cost 1
      else 0 := by
  have hc : ∀ x, ((loop t acc c).den x).cost 1 = iterCostLim (fun s z => (Rand.bind (Rand.work 1 s.length) fun _ =>
      if acc (t.final s) then Rand.map Sum.inl (c.den (t.apply s)) else Rand.pure (Sum.inr (t.apply s))).dist z)
      (fun s => (Rand.bind (Rand.work 1 s.length) fun _ =>
      if acc (t.final s) then Rand.map Sum.inl (c.den (t.apply s)) else Rand.pure (Sum.inr (t.apply s))).cost 1) x := by
    intro x; rw [den, cost_iter]; rfl
  simp_rw [hc]
  rw [iterCostLim_fix, costOp, cost_bind_work, tsum_bind, tsum_unit, dist_work, one_mul, add_assoc]
  congr 1
  split_ifs
  · rw [cost_map, tsum_rmap]; rfl
  · rw [cost_pure, tsum_rpure, zero_add]; rfl

/-- Entry value: the potential at the entry of a fragment is its denotation. -/
theorem contV_entry : ∀ (C : Code r) (a : ℕ) (G : List (Col r) → ℝ≥0∞) (cols : List (Col r)),
    contV C a a G cols = ∑' y, (C.den cols).dist y * G y
  | op o, a, G, cols => by rw [contV, tsum_den_op]
  | rnd o, a, G, cols => by rw [contV, tsum_den_rnd]
  | seq c₁ c₂, a, G, cols => by
    rw [contV, if_pos (by have := size_pos c₁; omega), contV_entry c₁, tsum_den_seq]
    simp_rw [contV_entry c₂]
  | ite t acc c₁ c₂, a, G, cols => by
    rw [contV, if_pos rfl, tsum_den_ite, contV_entry c₁, contV_entry c₂]
  | loop t acc c, a, G, cols => by rw [contV, if_pos rfl]

/-- Entry cost: the cost potential at the entry of a fragment is its cost plus the expected exit value. -/
theorem costV_entry : ∀ (C : Code r) (a : ℕ) (H : List (Col r) → ℝ≥0∞) (cols : List (Col r)),
    costV C a a H cols = (C.den cols).cost 1 + ∑' y, (C.den cols).dist y * H y
  | op o, a, H, cols => by rw [costV, tsum_den_op, cost_den_op]
  | rnd o, a, H, cols => by rw [costV, tsum_den_rnd, cost_den_rnd]
  | seq c₁ c₂, a, H, cols => by
    rw [costV, if_pos (by have := size_pos c₁; omega), costV_entry c₁, tsum_den_seq, cost_den_seq]
    simp_rw [costV_entry c₂, mul_add]
    rw [ENNReal.tsum_add, add_assoc]
  | ite t acc c₁ c₂, a, H, cols => by
    rw [costV, if_pos rfl, tsum_den_ite, costV_entry c₁, costV_entry c₂, cost_den_ite]
    split_ifs <;> ring
  | loop t acc c, a, H, cols => by rw [costV, if_pos rfl]

/-- The loop value satisfies its one-iteration equation. -/
theorem loopV (t : ColOp r) (acc : OpSt r → Bool) (c : Code r) (a : ℕ) (G : List (Col r) → ℝ≥0∞)
    (cols : List (Col r)) :
    ∑' y, ((loop t acc c).den cols).dist y * G y =
      if acc (t.final cols) then contV c (a + 1) (a + 1) (fun x => ∑' y, ((loop t acc c).den x).dist y * G y)
        (t.apply cols)
      else G (t.apply cols) := by
  rw [tsum_den_loop, contV_entry]

/-- The loop cost satisfies its one-iteration equation. -/
theorem loopC (t : ColOp r) (acc : OpSt r → Bool) (c : Code r) (a : ℕ) (H : List (Col r) → ℝ≥0∞)
    (cols : List (Col r)) :
    ((loop t acc c).den cols).cost 1 + ∑' y, ((loop t acc c).den cols).dist y * H y =
      (cols.length + 1 : ℝ≥0∞) + if acc (t.final cols) then costV c (a + 1) (a + 1)
        (fun x => ((loop t acc c).den x).cost 1 + ∑' y, ((loop t acc c).den x).dist y * H y) (t.apply cols)
      else H (t.apply cols) := by
  rw [cost_den_loop, tsum_den_loop, costV_entry]
  split_ifs
  · simp_rw [mul_add]
    rw [ENNReal.tsum_add]
    ring
  · ring

end Code

end RM

end RegularSampling
