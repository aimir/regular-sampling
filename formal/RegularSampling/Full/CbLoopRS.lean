/-
  The conditional-Bernoulli loop machine.

  `cbLoopRS apx addS` decides the elements of a fixed list `l₀` in order, on the layout `7 + 64`: coin registers
  `0..6` (for `apxCoinRS`), then the body registers with position `t` (5), the number `k` still to choose (6), the
  chosen set `S` (7, encoded), the loop flag (8) and the length `L` (9). A step with `0 < k ≤ L − t` tosses the machine
  coin `apxCoinRS apx` (whose approximation program `apx` reads `t`, `k` and the node data) and, on heads, runs `addS`
  (adding `l₀[t]` to `S`) and decrements `k`; other steps only advance (their coin is constant).
  `cbLoop_impl` shows that the loop implements `condBernoulli l₀ x k₀ c`.
-/
import RegularSampling.Machine.RM.CbLoop
import RegularSampling.Full.RSTopMain
import RegularSampling.Full.FBStepRS
import RegularSampling.Full.FBStepSlot
import RegularSampling.Full.FBPart

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### The iteration -/

section CbRand

variable {α : Type} [DecidableEq α]

/-- The coin's bias at the head `a` of `a :: rest`, with `k` to choose. -/
def cbX (x : α → ℝ) (a : α) (rest : List α) (k : ℕ) : ℝ :=
  x a * ((rest.map x : Multiset ℝ).esymm (k - 1)) / ((a :: rest).map x : Multiset ℝ).esymm k

/-- The state after the coin. -/
def cbUpd (a : α) (rest : List α) (k : ℕ) (S : Finset α) (b : Bool) : List α × ℕ × Finset α :=
  if b ∧ 0 < k then (rest, k - 1, insert a S) else (rest, k, S)

/-- The step of `condBernoulli`. -/
def cbBody (x : α → ℝ) (c : ℕ) : List α × ℕ × Finset α → Rand ((List α × ℕ × Finset α) ⊕ Finset α)
  | (l, k, S) => match l with
    | [] => .pure (.inr S)
    | a :: rest => .bind (realCoin (cbX x a rest k) c) fun b => .pure (.inl (cbUpd a rest k S b))

theorem condBernoulli_eq_iter (l : List α) (x : α → ℝ) (k c : ℕ) :
    condBernoulli l x k c = Rand.iter (l, k, ∅) (cbBody x c) := rfl

/-- The final states. -/
def cbFin : List α × ℕ × Finset α → Option (Finset α)
  | ([], _, S) => some S
  | (_ :: _, _, _) => none

theorem cbFin_spec (x : α → ℝ) (c : ℕ) : ∀ s b, cbFin s = some b → cbBody x c s = Rand.pure (.inr b)
  | ([], _, S), b, h => by simp only [cbFin, Option.some.injEq] at h; subst h; rfl
  | (_ :: _, _, _), _, h => by simp [cbFin] at h

theorem dist_bind_pure_ne {γ δ : Type} {q : Rand γ} {f : γ → δ} {y : δ}
    (h : (Rand.bind q fun b => Rand.pure (f b)).dist y ≠ 0) : ∃ b, f b = y := by
  classical
  by_contra hn
  push_neg at hn
  apply h
  rw [dist_bind]
  refine ENNReal.tsum_eq_zero.2 fun b => ?_
  rw [dist_pure, if_neg (hn b), mul_zero]

theorem cbBody_rank (x : α → ℝ) (c : ℕ) :
    ∀ s s', (cbBody x c s).dist (.inl s') ≠ 0 → s'.1.length < s.1.length
  | ([], _, S), s', h => by
    exfalso; apply h; show (Rand.pure _).dist _ = 0; rw [dist_pure, if_neg (by simp)]
  | (a :: rest, k, S), s', h => by
    obtain ⟨b, hb⟩ := dist_bind_pure_ne h
    simp only [Sum.inl.injEq] at hb
    subst hb
    unfold cbUpd; split_ifs <;> simp

/-- **`condBernoulli` as a lookahead iteration.** -/
theorem condBernoulli_look (l : List α) (x : α → ℝ) (k c : ℕ) :
    (∀ y, (Rand.iter (l, k, ∅) (look (cbBody x c) cbFin)).dist y = (condBernoulli l x k c).dist y) ∧
      ∀ e, (Rand.iter (l, k, ∅) (look (cbBody x c) cbFin)).cost e = (condBernoulli l x k c).cost e := by
  rw [condBernoulli_eq_iter]
  exact iter_look (cbBody x c) cbFin (cbFin_spec x c) (fun s => s.1.length) (cbBody_rank x c) _

theorem dist_eq_of_tsum {ε : Type} {r₁ r₂ : Rand ε} (h : ∀ G : ε → ℝ≥0∞, ∑' z, r₁.dist z * G z = ∑' z, r₂.dist z * G z)
    (y : ε) : r₁.dist y = r₂.dist y := by
  classical
  have := h (fun z => if z = y then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at this
  rwa [tsum_ite_eq, tsum_ite_eq] at this

theorem cost_bind_pure {γ δ : Type} (q : Rand γ) (g : γ → δ) (e : ℕ) :
    (Rand.bind q fun b => Rand.pure (g b)).cost e = q.cost e := by
  rw [cost_bind]; simp [cost_pure]

theorem map_bind_pure_dist {γ δ ε : Type} (q : Rand γ) (g : γ → δ) (f : δ → ε) (y : ε) :
    (Rand.map f (Rand.bind q fun b => Rand.pure (g b))).dist y = (Rand.bind q fun b => Rand.pure (f (g b))).dist y :=
  dist_eq_of_tsum (fun G => by rw [tsum_rmap, tsum_bind, tsum_bind]; simp_rw [tsum_rpure]) y

/-- The lookahead step at a nonfinal state. -/
theorem look_cons_dist (x : α → ℝ) (c : ℕ) (a : α) (rest : List α) (k : ℕ) (S : Finset α) (y) :
    (look (cbBody x c) cbFin (a :: rest, k, S)).dist y =
      (Rand.bind (realCoin (cbX x a rest k) c) fun b => Rand.pure (lookF cbFin (.inl (cbUpd a rest k S b)))).dist y :=
  map_bind_pure_dist _ _ _ y

theorem look_cons_cost (x : α → ℝ) (c : ℕ) (a : α) (rest : List α) (k : ℕ) (S : Finset α) (e : ℕ) :
    (look (cbBody x c) cbFin (a :: rest, k, S)).cost e = (realCoin (cbX x a rest k) c).cost e := by
  rw [look, cost_map]; exact cost_bind_pure _ _ e

theorem lookF_cb (s : List α × ℕ × Finset α) :
    lookF cbFin (.inl s) = if s.1 = [] then .inr s.2.2 else .inl s := by
  obtain ⟨l, k, S⟩ := s
  cases l <;> rfl

end CbRand

/-! ### The machine -/

section Machine

/-- Body registers of the layout `7 + 64`. -/
abbrev PR (i : Fin 64) : Fin (7 + 64) := Fin.natAdd 7 i

/-- `0 < k ≤ L − t`. -/
def needE : RM.LE (7 + 64) := .bin .mul (.bin .lt (.const 0) (.var (PR 6)))
  (.bin .lt (.var (PR 6)) (.bin .add (.bin .sub (.var (PR 9)) (.var (PR 5))) (.const 1)))

/-- `t := t + 1; f := (t < L)`. -/
def advL : LS (7 + 64) := .seq (.assign (PR 5) (.bin .add (.var (PR 5)) (.const 1)))
  (.assign (PR 8) (.bin .lt (.var (PR 5)) (.var (PR 9))))

/-- After the coin: on heads add the element and decrement `k`; clear the coin; advance. -/
def updL (addS : LS (7 + 64)) : LS (7 + 64) :=
  .seq (.ite (.var (vA 64 3)) (.seq addS (.assign (PR 6) (.bin .sub (.var (PR 6)) (.const 1)))) .skip)
    (.seq (.assign (vA 64 3) (.const 0)) advL)

/-- One step of the loop. -/
def cbStepRS (apx : RS (7 + 64)) (addS : LS (7 + 64)) : RS (7 + 64) :=
  .ite needE (.seq (apxCoinRS apx) (.det (updL addS))) (.det advL)

/-- **The conditional-Bernoulli loop.** -/
def cbLoopRS (apx : RS (7 + 64)) (addS : LS (7 + 64)) : RS (7 + 64) :=
  .loop (.var (PR 8)) (cbStepRS apx addS)

/-- The loop registers over a base. -/
def stP (σ₀ : Fin 64 → ℕ) (t k s f : ℕ) : Fin 64 → ℕ :=
  Function.update (Function.update (Function.update (Function.update σ₀ 5 t) 6 k) 7 s) 8 f

section StP
variable (σ₀ : Fin 64 → ℕ) (t k s f : ℕ)

@[simp] theorem stP_5 : stP σ₀ t k s f 5 = t := by simp [stP]
@[simp] theorem stP_6 : stP σ₀ t k s f 6 = k := by simp [stP]
@[simp] theorem stP_7 : stP σ₀ t k s f 7 = s := by simp [stP]
@[simp] theorem stP_8 : stP σ₀ t k s f 8 = f := by simp [stP]
@[simp] theorem stP_9 : stP σ₀ t k s f 9 = σ₀ 9 := by simp [stP]

theorem stP_upd5 (t' : ℕ) : Function.update (stP σ₀ t k s f) 5 t' = stP σ₀ t' k s f := by
  funext i; simp only [stP, Function.update_apply]; split_ifs <;> simp_all
theorem stP_upd6 (k' : ℕ) : Function.update (stP σ₀ t k s f) 6 k' = stP σ₀ t k' s f := by
  funext i; simp only [stP, Function.update_apply]; split_ifs <;> simp_all
theorem stP_upd8 (f' : ℕ) : Function.update (stP σ₀ t k s f) 8 f' = stP σ₀ t k s f' := by
  funext i; simp only [stP, Function.update_apply]; split_ifs <;> simp_all

theorem msz_stP {W : ℕ} (h0 : msz σ₀ ≤ W) (ht : Nat.size t ≤ W) (hk : Nat.size k ≤ W) (hs : Nat.size s ≤ W)
    (hf : Nat.size f ≤ W) : msz (stP σ₀ t k s f) ≤ W :=
  msz_update_le' (msz_update_le' (msz_update_le' (msz_update_le' h0 _ ht) _ hk) _ hs) _ hf

end StP

theorem append_update_PR (r : Fin 7 → ℕ) (σ : Fin 64 → ℕ) (i : Fin 64) (v : ℕ) :
    Function.update (Fin.append r σ) (PR i) v = Fin.append r (Function.update σ i v) := by
  funext t
  refine Fin.addCases (fun t => ?_) (fun t => ?_) t
  · rw [Function.update_of_ne (show Fin.castAdd 64 t ≠ PR i from (HL.natAdd_ne_vA i t).symm), Fin.append_left,
      Fin.append_left]
  · rw [Fin.append_right]
    by_cases h : t = i
    · subst h; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h' => h (Fin.natAdd_injective _ _ h')), Function.update_of_ne h,
        Fin.append_right]

theorem eval_PR (r : Fin 7 → ℕ) (σ : Fin 64 → ℕ) (i : Fin 64) :
    (RM.LE.var (PR i)).eval (Fin.append r σ) = σ i := by
  simp only [RM.LE.eval, PR, Fin.append_right]

theorem eval_vA (r : Fin 7 → ℕ) (σ : Fin 64 → ℕ) (i : Fin 7) :
    (RM.LE.var (vA 64 i)).eval (Fin.append r σ) = r i := by
  simp only [RM.LE.eval, append_vA]

theorem cr_upd3 (j u f r ap an b x : ℕ) : Function.update (cr j u f r ap an b) 3 x = cr j u f x ap an b := by
  funext i; fin_cases i <;> rfl

theorem needE_eval (r : Fin 7 → ℕ) (σ₀ : Fin 64 → ℕ) (t k s f : ℕ) :
    needE.eval (Fin.append r (stP σ₀ t k s f)) ≠ 0 ↔ 0 < k ∧ k ≤ σ₀ 9 - t := by
  simp only [needE, RM.LE.eval, BOp.f, eval_PR, stP_5, stP_6, stP_9]
  constructor
  · intro h
    by_contra hn
    apply h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · simp [hk]
    · have : ¬ k < σ₀ 9 - t + 1 := by omega
      simp [this]
  · rintro ⟨h1, h2⟩
    have : k < σ₀ 9 - t + 1 := by omega
    simp [h1, this]

theorem advL_run (r : Fin 7 → ℕ) (σ₀ : Fin 64 → ℕ) (t k s f : ℕ) {W : ℕ}
    (hW : msz (Fin.append r (stP σ₀ t k s f)) ≤ W) (hW' : msz (Fin.append r (stP σ₀ (t + 1) k s f)) ≤ W) :
    LS.Run advL (Fin.append r (stP σ₀ t k s f))
      (Fin.append r (stP σ₀ (t + 1) k s (decide (t + 1 < σ₀ 9)).toNat)) 12 W := by
  have h1 := LS.Run.assign (PR 5) (.bin .add (.var (PR 5)) (.const 1)) hW
  rw [show (RM.LE.bin .add (.var (PR 5)) (.const 1) : RM.LE (7 + 64)).eval (Fin.append r (stP σ₀ t k s f)) = t + 1
    by simp [RM.LE.eval, BOp.f, eval_PR], append_update_PR, stP_upd5] at h1
  have h2 := LS.Run.assign (PR 8) (.bin .lt (.var (PR 5)) (.var (PR 9))) hW'
  rw [show (RM.LE.bin .lt (.var (PR 5)) (.var (PR 9)) : RM.LE (7 + 64)).eval (Fin.append r (stP σ₀ (t + 1) k s f)) =
    (decide (t + 1 < σ₀ 9)).toNat by simp [RM.LE.eval, BOp.f, eval_PR], append_update_PR, stP_upd8] at h2
  exact h1.seq h2

theorem msz_st {W : ℕ} (r : Fin 7 → ℕ) (hr : ∀ i, r i ≤ 1) (σ₀ : Fin 64 → ℕ) (t k s f : ℕ) (h0 : msz σ₀ ≤ W)
    (ht : Nat.size t ≤ W) (hk : Nat.size k ≤ W) (hs : Nat.size s ≤ W) (hf : f ≤ 1) (h1 : 1 ≤ W) :
    msz (Fin.append r (stP σ₀ t k s f)) ≤ W := by
  have hr' : ∀ i, Nat.size (r i) ≤ 1 := fun i => Nat.size_le.2 (by have := hr i; omega)
  have hf' : Nat.size f ≤ W := (Nat.size_le.2 (by omega : f < 2 ^ 1)).trans h1
  exact (msz_append_cr r _ 1 hr').trans (max_le h1 (msz_stP σ₀ t k s f h0 ht hk hs hf'))

theorem cr_le_one {j u f r ap an b : ℕ} (hj : j ≤ 1) (hu : u ≤ 1) (hf : f ≤ 1) (hr : r ≤ 1) (hap : ap ≤ 1)
    (han : an ≤ 1) (hb : b ≤ 1) : ∀ i, cr j u f r ap an b i ≤ 1 := by
  intro i; fin_cases i <;> simpa

theorem updL_run_true (addS : LS (7 + 64)) (σ₀ : Fin 64 → ℕ) (t k s s' : ℕ) {Sa W : ℕ}
    (hadd : LS.Run addS (Fin.append (cr 0 0 0 1 0 0 0) (stP σ₀ t k s 1)) (Fin.append (cr 0 0 0 1 0 0 0) (stP σ₀ t k s' 1))
      Sa W)
    (h0 : msz σ₀ ≤ W) (ht : Nat.size (t + 1) ≤ W) (hk : Nat.size k ≤ W) (hs : Nat.size s ≤ W) (hs' : Nat.size s' ≤ W)
    (h1 : 1 ≤ W) :
    LS.Run (updL addS) (Fin.append (cr 0 0 0 1 0 0 0) (stP σ₀ t k s 1))
      (Fin.append (cr 0 0 0 0 0 0 0) (stP σ₀ (t + 1) (k - 1) s' (decide (t + 1 < σ₀ 9)).toNat)) (Sa + 30) W := by
  have ht' : Nat.size t ≤ W := (Nat.size_le_size (Nat.le_succ t)).trans ht
  have hk' : Nat.size (k - 1) ≤ W := (Nat.size_le_size (Nat.sub_le k 1)).trans hk
  have c1 : ∀ i, cr 0 0 0 1 0 0 0 i ≤ 1 := cr_le_one (by omega) (by omega) (by omega) le_rfl (by omega) (by omega) (by omega)
  have c0 : ∀ i, cr 0 0 0 0 0 0 0 i ≤ 1 := cr_le_one (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  -- add, then `k := k − 1`
  have hk1 := LS.Run.assign (PR 6) (.bin .sub (.var (PR 6)) (.const 1))
    (msz_st _ c1 σ₀ t k s' 1 h0 ht' hk hs' le_rfl h1 (W := W))
  rw [show (RM.LE.bin .sub (.var (PR 6)) (.const 1) : RM.LE (7 + 64)).eval
      (Fin.append (cr 0 0 0 1 0 0 0) (stP σ₀ t k s' 1)) = k - 1 by simp [RM.LE.eval, BOp.f, eval_PR],
    append_update_PR, stP_upd6] at hk1
  have hite := LS.Run.ite_pos (c := .var (vA 64 3)) (t := .skip) (by rw [eval_vA]; simp [cr]) (hadd.seq hk1)
    (msz_st _ c1 σ₀ t k s 1 h0 ht' hk hs le_rfl h1)
  -- clear the coin
  have hc := LS.Run.assign (vA 64 3) (.const 0) (msz_st _ c1 σ₀ t (k - 1) s' 1 h0 ht' hk' hs' le_rfl h1 (W := W))
  rw [show (RM.LE.const 0 : RM.LE (7 + 64)).eval (Fin.append (cr 0 0 0 1 0 0 0) (stP σ₀ t (k - 1) s' 1)) = 0 from rfl,
    HL.append_update_vA, cr_upd3] at hc
  have ha := advL_run (cr 0 0 0 0 0 0 0) σ₀ t (k - 1) s' 1 (msz_st _ c0 σ₀ t (k - 1) s' 1 h0 ht' hk' hs' le_rfl h1)
    (msz_st _ c0 σ₀ (t + 1) (k - 1) s' 1 h0 ht hk' hs' le_rfl h1)
  refine (hite.seq (hc.seq ha)).mono ?_ le_rfl
  simp only [RM.LE.steps]; omega

theorem updL_run_false (addS : LS (7 + 64)) (σ₀ : Fin 64 → ℕ) (t k s : ℕ) {W : ℕ}
    (h0 : msz σ₀ ≤ W) (ht : Nat.size (t + 1) ≤ W) (hk : Nat.size k ≤ W) (hs : Nat.size s ≤ W) (h1 : 1 ≤ W) :
    LS.Run (updL addS) (Fin.append (cr 0 0 0 0 0 0 0) (stP σ₀ t k s 1))
      (Fin.append (cr 0 0 0 0 0 0 0) (stP σ₀ (t + 1) k s (decide (t + 1 < σ₀ 9)).toNat)) 30 W := by
  have ht' : Nat.size t ≤ W := (Nat.size_le_size (Nat.le_succ t)).trans ht
  have c0 : ∀ i, cr 0 0 0 0 0 0 0 i ≤ 1 := cr_le_one (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)
  have hW0 := msz_st _ c0 σ₀ t k s 1 h0 ht' hk hs le_rfl h1
  have hite := LS.Run.ite_neg (c := .var (vA 64 3)) (s := .seq addS (.assign (PR 6) (.bin .sub (.var (PR 6)) (.const 1))))
    (by rw [eval_vA]; rfl) LS.Run.skip hW0
  have hc := LS.Run.assign (vA 64 3) (.const 0) hW0
  rw [show (RM.LE.const 0 : RM.LE (7 + 64)).eval (Fin.append (cr 0 0 0 0 0 0 0) (stP σ₀ t k s 1)) = 0 from rfl,
    HL.append_update_vA, cr_upd3] at hc
  have ha := advL_run (cr 0 0 0 0 0 0 0) σ₀ t k s 1 hW0 (msz_st _ c0 σ₀ (t + 1) k s 1 h0 ht hk hs le_rfl h1)
  refine (hite.seq (hc.seq ha)).mono ?_ le_rfl
  simp only [RM.LE.steps]; omega

end Machine

end

end FullParams

end RegularSampling
