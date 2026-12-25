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

/-! ### Implementation -/

section Impl

theorem Impl.congr_law {α β : Type} {e : ℕ} {p : Rand α} {q r : Rand β} {F : β → α} {K : ℝ≥0∞} (h : Impl p q F K e)
    (hl : ∀ y, q.dist y = r.dist y) (hc : q.cost e ≤ r.cost e) : Impl p r F K e :=
  ⟨fun G => by rw [h.1 G]; exact tsum_congr fun b => by rw [hl b], h.2.trans (by gcongr)⟩

theorem Impl.cond_tail' {a : ℕ} {β : Type} {e : ℕ} {p : Rand (Fin a → ℕ)} {q : Rand β} {F : β → Fin a → ℕ}
    {K K₀ : ℝ≥0∞} (h : Impl p q F K e) (cc : (Fin a → ℕ) → ℕ) (hc : ∀ b, q.dist b ≠ 0 → (cc (F b) : ℝ≥0∞) ≤ K₀) :
    Impl (Rand.bind p fun σ' => Rand.bind (Rand.work (cc σ') 0) fun _ => Rand.pure σ') q F (K + K₀) e := by
  have hb := Impl.bind (k₁ := fun σ' => Rand.bind (Rand.work (cc σ') 0) fun _ => Rand.pure σ')
    (k₂ := fun b => Rand.pure b) (G' := F) h (fun b hb => by
      have := Impl.work_left (e := e) (cc (F b)) (Impl.pure_pure (F := F) b) (hc b hb)
      simpa using this)
  have := Impl.of_bind_pure (g := id) (by simpa using hb)
  simpa using this

theorem KAp_mono (Ka : ℝ≥0∞) (k b : ℕ) {m m' : ℕ} (h : m ≤ m') : KAp Ka k b m ≤ KAp Ka k b m' := by
  unfold KAp KO
  have h1 : max b m ≤ max b m' := max_le_max le_rfl h
  have h2 : KR k (max b m) ≤ KR k (max b m') := by unfold KR; gcongr
  have h3 := opc_mono' (k := k) (max_le_max h1 (le_refl 2))
  have h4 := opc_mono' (k := k) (max_le_max h1 (le_refl 12))
  gcongr

theorem esymm_eq_zero_of_lt {s : Multiset ℝ} {k : ℕ} (h : Multiset.card s < k) : s.esymm k = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]; simp

theorem dist_bind_pure_const {γ δ : Type} (q : Rand γ) (hq : ∑' b, q.dist b = 1) (f : γ → δ) (z : δ)
    (hf : ∀ b, q.dist b ≠ 0 → f b = z) (y : δ) :
    (Rand.bind q fun b => Rand.pure (f b)).dist y = (Rand.pure z).dist y := by
  rw [dist_bind]
  calc ∑' b, q.dist b * (Rand.pure (f b)).dist y = ∑' b, q.dist b * (Rand.pure z).dist y :=
        tsum_congr fun b => by
          by_cases h : q.dist b = 0
          · rw [h, zero_mul, zero_mul]
          · rw [hf b h]
    _ = (Rand.pure z).dist y := by rw [ENNReal.tsum_mul_right, hq, one_mul]

theorem realCoin_tsum (z : ℝ) (c : ℕ) : ∑' b, (realCoin z c).dist b = 1 := by
  rw [Rand.tsum_bool, add_comm]; exact Rand.realCoin_mass c z

theorem one_le_realCoin_cost (z : ℝ) {c : ℕ} (hc : 1 ≤ c) (e : ℕ) : 1 ≤ (realCoin z c).cost e := by
  rw [realCoin, Rand.cost_bind_work]
  refine le_trans ?_ le_self_add
  exact_mod_cast Nat.mul_le_mul hc (Nat.one_le_pow _ _ (by omega))

variable {α : Type} [DecidableEq α]

/-- The state encoding of the loop. -/
def cbE (σ₀ : Fin 64 → ℕ) (L : ℕ) (encS : Finset α → ℕ) (s : List α × ℕ × Finset α) : Fin (7 + 64) → ℕ :=
  Fin.append (cr 0 0 0 0 0 0 0) (stP σ₀ (L - s.1.length) s.2.1 (encS s.2.2) 1)

/-- The result encoding of the loop. -/
def cbOut (σ₀ : Fin 64 → ℕ) (L k₀ : ℕ) (encS : Finset α → ℕ) (S : Finset α) : Fin (7 + 64) → ℕ :=
  Fin.append (cr 0 0 0 0 0 0 0) (stP σ₀ L (k₀ - S.card) (encS S) 0)

/-- The loop invariant: a nonempty suffix at the right position, `k + |S| = k₀`, and `S` among the decided
elements. -/
def CbInv (l₀ : List α) (k₀ : ℕ) (s : List α × ℕ × Finset α) : Prop :=
  s.1 ≠ [] ∧ l₀.drop (l₀.length - s.1.length) = s.1 ∧ s.2.1 + s.2.2.card = k₀ ∧
    s.2.2 ⊆ (l₀.take (l₀.length - s.1.length)).toFinset

theorem drop_cons_facts {l₀ : List α} {t : ℕ} {a : α} {rest : List α} (h : l₀.drop t = a :: rest) :
    t + rest.length + 1 = l₀.length ∧ l₀.drop (t + 1) = rest ∧ l₀.take (t + 1) = l₀.take t ++ [a] := by
  have hl := congrArg List.length h
  simp only [List.length_drop, List.length_cons] at hl
  refine ⟨by omega, ?_, ?_⟩
  · rw [← List.drop_drop, h]; rfl
  · rw [List.take_add, h]; rfl

theorem not_mem_take_of_drop {l₀ : List α} (hnd : l₀.Nodup) {t : ℕ} {a : α} {rest : List α}
    (h : l₀.drop t = a :: rest) : a ∉ l₀.take t := by
  intro ha
  have := List.take_append_drop t l₀
  rw [h] at this
  rw [← this] at hnd
  exact (List.nodup_append.1 hnd).2.2 a ha a (List.mem_cons_self) rfl

end Impl

/-! ### The step -/

section Step

variable {α : Type} [DecidableEq α]

/-- **Hypotheses of the loop**: the coin approximations `A t k` (within `1` of `2^j` times the bias, with the size
bounds of the approximation coin), the approximation program and the adder on the loop states, and size bounds. -/
structure CbHyp (kk b₀ : ℕ) (apx : RS (7 + 64)) (addS : LS (7 + 64)) (l₀ : List α) (x : α → ℝ) (k₀ c : ℕ)
    (σ₀ : Fin 64 → ℕ) (encS : Finset α → ℕ) (W Sa C : ℕ) (A : ℕ → ℕ → ℕ → ℤ) (Ka : ℝ≥0∞) (e : ℕ) : Prop where
  hc : 1 ≤ c
  he : 53 ≤ e
  hL : σ₀ 9 = l₀.length
  hnd : l₀.Nodup
  h0 : msz σ₀ ≤ W
  hLW : Nat.size (l₀.length + 1) ≤ W
  hkW : Nat.size k₀ ≤ W
  hSW : ∀ S, S ⊆ l₀.toFinset → Nat.size (encS S) ≤ W
  h1 : 1 ≤ W
  hC : addS.mc ≤ C
  hC1 : 1 ≤ C
  hA : ∀ t a rest k, l₀.drop t = a :: rest → 0 < k → k ≤ rest.length + 1 →
    ∀ j, |(A t k j : ℝ) - 2 ^ j * cbX x a rest k| ≤ 1
  hAsz : ∀ t k j, Nat.size (A t k j).natAbs ≤ c + j + 1
  hapx : ∀ t a rest k S, l₀.drop t = a :: rest → 0 < k → k ≤ rest.length + 1 → S ⊆ (l₀.take t).toFinset →
    ∀ j u, u < 2 ^ j → Impl (apx.den kk b₀ (apE (stP σ₀ t k (encS S) 1) (j, u))) (Rand.work c (c + j))
      (fun _ => apA (stP σ₀ t k (encS S) 1) (A t k) j u) Ka e
  hadd : ∀ t a rest k S, l₀.drop t = a :: rest → 0 < k → k ≤ k₀ → S ⊆ (l₀.take t).toFinset →
    LS.Run addS (Fin.append (cr 0 0 0 1 0 0 0) (stP σ₀ t k (encS S) 1))
      (Fin.append (cr 0 0 0 1 0 0 0) (stP σ₀ t k (encS (insert a S)) 1)) Sa W

/-- The step's constant. -/
def KcbStep (Ka : ℝ≥0∞) (kk b₀ W Sa C e : ℕ) (addS : LS (7 + 64)) : ℝ≥0∞ :=
  KAp Ka kk b₀ W * (8 * (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j * (((j + 1 : ℕ) : ℝ≥0∞) ^ e)) + 1) +
    (detK kk b₀ (Sa + 30) W C (updL addS).nnm : ℝ≥0∞) + (detK kk b₀ 12 W C advL.nnm : ℝ≥0∞) +
    (Kcond kk b₀ needE W : ℝ≥0∞)

theorem needE_mc : needE.mc ≤ 5 := by decide
theorem advL_mc : advL.mc ≤ 1 := by decide

theorem updL_mc (addS : LS (7 + 64)) {C : ℕ} (h : addS.mc ≤ C) (h1 : 1 ≤ C) : (updL addS).mc ≤ C := by
  have := advL_mc
  simp only [updL, LS.mc, RM.LE.mc, max_le_iff] at this ⊢
  simp only [Nat.size_one, Nat.size_zero]
  omega

end Step

section StepImpl

variable {α : Type} [DecidableEq α]

theorem take_sub {l₀ : List α} (t : ℕ) : (l₀.take t).toFinset ⊆ l₀.toFinset := fun y hy =>
  List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hy))

theorem mem_of_drop {l₀ : List α} {t : ℕ} {a : α} {rest : List α} (h : l₀.drop t = a :: rest) : a ∈ l₀ :=
  List.mem_of_mem_drop (h ▸ List.mem_cons_self)

set_option maxHeartbeats 4000000 in
/-- **One step of the loop implements the lookahead step.** -/
theorem cbStep_impl {kk b₀ : ℕ} {apx : RS (7 + 64)} {addS : LS (7 + 64)} {l₀ : List α} {x : α → ℝ} {k₀ c : ℕ}
    {σ₀ : Fin 64 → ℕ} {encS : Finset α → ℕ} {W Sa C : ℕ} {A : ℕ → ℕ → ℕ → ℤ} {Ka : ℝ≥0∞} {e : ℕ}
    (H : CbHyp kk b₀ apx addS l₀ x k₀ c σ₀ encS W Sa C A Ka e) (s : List α × ℕ × Finset α) (hs : CbInv l₀ k₀ s) :
    Impl ((cbStepRS apx addS).den kk b₀ (cbE σ₀ l₀.length encS s)) (look (cbBody x c) cbFin s)
      (Sum.elim (cbE σ₀ l₀.length encS) (cbOut σ₀ l₀.length k₀ encS)) (KcbStep Ka kk b₀ W Sa C e addS) e := by
  obtain ⟨l', k, S⟩ := s
  obtain ⟨hne, hdrop, hkS, hSsub⟩ := hs
  simp only at hne hdrop hkS hSsub
  cases l' with
  | nil => exact absurd rfl hne
  | cons a rest =>
  set L := l₀.length with hLdef
  set t := L - (a :: rest).length with htdef
  obtain ⟨hlen, hdrop1, htake1⟩ := drop_cons_facts hdrop
  have hlen' : (a :: rest).length = rest.length + 1 := rfl
  have haS : a ∉ S := fun h => not_mem_take_of_drop H.hnd hdrop (List.mem_toFinset.1 (hSsub h))
  have haL : a ∈ l₀ := mem_of_drop hdrop
  have hS0 : S ⊆ l₀.toFinset := hSsub.trans (take_sub t)
  have hS1 : insert a S ⊆ l₀.toFinset := Finset.insert_subset (List.mem_toFinset.2 haL) hS0
  have hkk : k ≤ k₀ := by omega
  have hsz_t1 : Nat.size (t + 1) ≤ W := (Nat.size_le_size (by omega : t + 1 ≤ L + 1)).trans H.hLW
  have hsz_t : Nat.size t ≤ W := (Nat.size_le_size (by omega : t ≤ t + 1)).trans hsz_t1
  have hsz_k : Nat.size k ≤ W := (Nat.size_le_size hkk).trans H.hkW
  have hsz_S := H.hSW S hS0
  have hsz_S1 := H.hSW _ hS1
  set σs := stP σ₀ t k (encS S) 1 with hσs
  have hE : cbE σ₀ L encS (a :: rest, k, S) = Fin.append (cr 0 0 0 0 0 0 0) σs := rfl
  have c0 : ∀ i, cr 0 0 0 0 0 0 0 i ≤ 1 := cr_le_one (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have c1 : ∀ i, cr 0 0 0 1 0 0 0 i ≤ 1 := cr_le_one (by omega) (by omega) (by omega) le_rfl (by omega)
    (by omega) (by omega)
  have hWσ : msz σs ≤ W := msz_stP σ₀ t k (encS S) 1 H.h0 hsz_t hsz_k hsz_S (by rw [Nat.size_one]; exact H.h1)
  have hWE : msz (Fin.append (cr 0 0 0 0 0 0 0) σs) ≤ W := msz_st _ c0 σ₀ t k (encS S) 1 H.h0 hsz_t hsz_k hsz_S le_rfl H.h1
  have hL9 : σ₀ 9 = L := H.hL
  -- the targets of the step
  have hF : ∀ (k' : ℕ) (S' : Finset α), k' + S'.card = k₀ → S' ⊆ l₀.toFinset →
      Sum.elim (cbE σ₀ L encS) (cbOut σ₀ L k₀ encS) (lookF cbFin (.inl (rest, k', S'))) =
        Fin.append (cr 0 0 0 0 0 0 0) (stP σ₀ (t + 1) k' (encS S') (decide (t + 1 < σ₀ 9)).toNat) := by
    intro k' S' hk' _
    rw [lookF_cb]
    by_cases hr : rest = []
    · subst hr
      simp only [if_true, Sum.elim_inr, cbOut]
      have h1 : t + 1 = L := by simp at hlen; omega
      have h2 : k₀ - S'.card = k' := by omega
      rw [hL9, h1, h2]; simp
    · simp only [hr, if_false, Sum.elim_inl, cbE]
      have h1 : L - rest.length = t + 1 := by omega
      have h2 : t + 1 < L := by have := List.length_pos_of_ne_nil hr; omega
      rw [h1, hL9]; simp [h2]
  by_cases hneed : 0 < k ∧ k ≤ rest.length + 1
  · -- the coin
    have hA' := H.hA t a rest k hdrop hneed.1 hneed.2
    have hcoin := apxCoinRS_realCoin kk b₀ apx σs (cbX x a rest k) (A t k) c H.hc Ka H.he hA' (H.hAsz t k)
      (H.hapx t a rest k S hdrop hneed.1 hneed.2 hSsub)
    have h₂ : ∀ b, (realCoin (cbX x a rest k) c).dist b ≠ 0 →
        Impl ((RS.det (updL addS)).den kk b₀ (apOut σs b)) (Rand.pure (lookF cbFin (.inl (cbUpd a rest k S b))))
          (Sum.elim (cbE σ₀ L encS) (cbOut σ₀ L k₀ encS)) (detK kk b₀ (Sa + 30) W C (updL addS).nnm) e := by
      intro b _
      cases b with
      | true =>
        have hrun : LS.Run (updL addS) (apOut σs true)
            (Fin.append (cr 0 0 0 0 0 0 0) (stP σ₀ (t + 1) (k - 1) (encS (insert a S)) (decide (t + 1 < σ₀ 9)).toNat))
            (Sa + 30) W :=
          updL_run_true addS σ₀ t k (encS S) (encS (insert a S))
            (H.hadd t a rest k S hdrop hneed.1 hkk hSsub) H.h0 hsz_t1 hsz_k hsz_S hsz_S1 H.h1
        have hW1 : msz (apOut σs true) ≤ W := msz_st _ c1 σ₀ t k (encS S) 1 H.h0 hsz_t hsz_k hsz_S le_rfl H.h1
        have hu : cbUpd a rest k S true = (rest, k - 1, insert a S) := by simp [cbUpd, hneed.1]
        have hx : Sum.elim (cbE σ₀ L encS) (cbOut σ₀ L k₀ encS) (lookF cbFin (.inl (cbUpd a rest k S true))) =
            Fin.append (cr 0 0 0 0 0 0 0) (stP σ₀ (t + 1) (k - 1) (encS (insert a S)) (decide (t + 1 < σ₀ 9)).toNat) := by
          rw [hu, hF (k - 1) (insert a S) (by rw [Finset.card_insert_of_notMem haS]; omega) hS1]
        exact Impl.det_run hrun C (updL_mc addS H.hC H.hC1) hW1 kk b₀ hx
      | false =>
        have hrun : LS.Run (updL addS) (apOut σs false)
            (Fin.append (cr 0 0 0 0 0 0 0) (stP σ₀ (t + 1) k (encS S) (decide (t + 1 < σ₀ 9)).toNat)) 30 W :=
          updL_run_false addS σ₀ t k (encS S) H.h0 hsz_t1 hsz_k hsz_S H.h1
        have hu : cbUpd a rest k S false = (rest, k, S) := by simp [cbUpd]
        have hx : Sum.elim (cbE σ₀ L encS) (cbOut σ₀ L k₀ encS) (lookF cbFin (.inl (cbUpd a rest k S false))) =
            Fin.append (cr 0 0 0 0 0 0 0) (stP σ₀ (t + 1) k (encS S) (decide (t + 1 < σ₀ 9)).toNat) := by
          rw [hu, hF k S hkS hS0]
        exact (Impl.det_run hrun C (updL_mc addS H.hC H.hC1) hWE kk b₀ hx).mono
          (by exact_mod_cast HL.detK_mono (k := kk) (b₀ := b₀) (by omega : 30 ≤ Sa + 30) le_rfl le_rfl le_rfl)
    have hb := Impl.bind' hcoin h₂
    have hlook := Impl.congr_law hb (r := look (cbBody x c) cbFin (a :: rest, k, S))
      (fun y => (look_cons_dist x c a rest k S y).symm)
      (by rw [look_cons_cost, cost_bind_pure])
    have hc1 : needE.eval (cbE σ₀ L encS (a :: rest, k, S)) ≠ 0 := by
      rw [hE, needE_eval, hL9]; omega
    have hw : ((condC kk b₀ needE (cbE σ₀ L encS (a :: rest, k, S)) +
        2 * opc kk (bitsE b₀ needE (cbE σ₀ L encS (a :: rest, k, S))) : ℕ) : ℝ≥0∞) ≤ (Kcond kk b₀ needE W : ℕ) := by
      exact_mod_cast cond_cost_le kk b₀ needE needE_mc (hE ▸ hWE)
    have hseq : Impl ((RS.seq (apxCoinRS apx) (.det (updL addS))).den kk b₀ (cbE σ₀ L encS (a :: rest, k, S)))
        (look (cbBody x c) cbFin (a :: rest, k, S)) (Sum.elim (cbE σ₀ L encS) (cbOut σ₀ L k₀ encS))
        (KAp Ka kk b₀ (msz σs) * (8 * (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j * (((j + 1 : ℕ) : ℝ≥0∞) ^ e)) + 1) +
          (detK kk b₀ (Sa + 30) W C (updL addS).nnm : ℝ≥0∞)) e := hlook
    have hite := Impl.ite_pos (q := .det advL) hc1 hseq hw
    refine hite.mono ?_
    generalize hX : (8 * (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j * (((j + 1 : ℕ) : ℝ≥0∞) ^ e)) + 1) = X
    have hK : KAp Ka kk b₀ (msz σs) * X ≤ KAp Ka kk b₀ W * X := by gcongr; exact KAp_mono Ka kk b₀ hWσ
    unfold KcbStep
    rw [hX]
    generalize (detK kk b₀ (Sa + 30) W C (updL addS).nnm : ℝ≥0∞) = D2
    generalize (detK kk b₀ 12 W C advL.nnm : ℝ≥0∞) = D3
    generalize ((Kcond kk b₀ needE W : ℕ) : ℝ≥0∞) = D4
    calc KAp Ka kk b₀ (msz σs) * X + D2 + D4 ≤ KAp Ka kk b₀ W * X + D2 + D4 := by gcongr
      _ ≤ KAp Ka kk b₀ W * X + D2 + D3 + D4 := add_le_add le_self_add le_rfl
  · -- no coin needed
    have hrun := advL_run (cr 0 0 0 0 0 0 0) σ₀ t k (encS S) 1 hWE
      (msz_st _ c0 σ₀ (t + 1) k (encS S) 1 H.h0 hsz_t1 hsz_k hsz_S le_rfl H.h1)
    have hd := Impl.det_run (e := e) hrun C (advL_mc.trans H.hC1) hWE kk b₀
      (x := lookF cbFin (.inl (rest, k, S))) (F := Sum.elim (cbE σ₀ L encS) (cbOut σ₀ L k₀ encS))
      (hF k S hkS hS0)
    have hl : ∀ y, (Rand.pure (lookF cbFin (.inl (rest, k, S)))).dist y =
        (look (cbBody x c) cbFin (a :: rest, k, S)).dist y := by
      intro y
      rw [look_cons_dist]
      refine (dist_bind_pure_const _ (realCoin_tsum _ c) _ _ (fun b hb => ?_) y).symm
      rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0; simp [cbUpd]
      · have hbig : rest.length + 1 < k := by omega
        have hX : cbX x a rest k = 0 := by
          unfold cbX
          rw [esymm_eq_zero_of_lt (s := (((a :: rest).map x : List ℝ) : Multiset ℝ)) (by simpa using hbig), div_zero]
        cases b with
        | true =>
          exfalso; apply hb
          rw [hX, (realCoin_dist 0 le_rfl zero_le_one c).1]; simp
        | false => simp [cbUpd]
    have hlook := Impl.congr_law hd hl (by rw [cost_pure]; exact zero_le)
    have hc0 : needE.eval (cbE σ₀ L encS (a :: rest, k, S)) = 0 := by
      by_contra h
      have h' : needE.eval (cbE σ₀ L encS (a :: rest, k, S)) ≠ 0 := h
      rw [hE, needE_eval, hL9] at h'
      exact hneed ⟨h'.1, by omega⟩
    have hw : ((condC kk b₀ needE (cbE σ₀ L encS (a :: rest, k, S)) +
        2 * opc kk (bitsE b₀ needE (cbE σ₀ L encS (a :: rest, k, S))) : ℕ) : ℝ≥0∞) ≤ (Kcond kk b₀ needE W : ℕ) := by
      exact_mod_cast cond_cost_le kk b₀ needE needE_mc (hE ▸ hWE)
    have hdet : Impl ((RS.det advL).den kk b₀ (cbE σ₀ L encS (a :: rest, k, S)))
        (look (cbBody x c) cbFin (a :: rest, k, S)) (Sum.elim (cbE σ₀ L encS) (cbOut σ₀ L k₀ encS))
        (detK kk b₀ 12 W C advL.nnm : ℝ≥0∞) e := hlook
    have hite := Impl.ite_neg (p := .seq (apxCoinRS apx) (.det (updL addS))) hc0 hdet hw
    refine hite.mono ?_
    unfold KcbStep
    generalize (KAp Ka kk b₀ W * (8 * (∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j * (((j + 1 : ℕ) : ℝ≥0∞) ^ e)) + 1)) = D1
    generalize (detK kk b₀ (Sa + 30) W C (updL addS).nnm : ℝ≥0∞) = D2
    generalize (detK kk b₀ 12 W C advL.nnm : ℝ≥0∞) = D3
    generalize ((Kcond kk b₀ needE W : ℕ) : ℝ≥0∞) = D4
    exact add_le_add le_add_self le_rfl

end StepImpl

/-! ### The loop -/

section LoopImpl

variable {α : Type} [DecidableEq α]

theorem cbUpd_cases (a : α) (rest : List α) (k : ℕ) (S : Finset α) (b : Bool) :
    (cbUpd a rest k S b).1 = rest ∧ ((cbUpd a rest k S b).2 = (k, S) ∨ (0 < k ∧ (cbUpd a rest k S b).2 = (k - 1, insert a S))) := by
  unfold cbUpd
  split_ifs with h
  · exact ⟨rfl, Or.inr ⟨h.2, rfl⟩⟩
  · exact ⟨rfl, Or.inl rfl⟩

theorem look_supp {x : α → ℝ} {c : ℕ} {a : α} {rest : List α} {k : ℕ} {S : Finset α} {y}
    (h : (look (cbBody x c) cbFin (a :: rest, k, S)).dist y ≠ 0) : ∃ b, lookF cbFin (.inl (cbUpd a rest k S b)) = y := by
  rw [look_cons_dist] at h
  exact dist_bind_pure_ne h

/-- The results' invariant. -/
def CbOinv (l₀ : List α) (S : Finset α) : Prop := S ⊆ l₀.toFinset

theorem cb_pres {l₀ : List α} (hnd : l₀.Nodup) {k₀ : ℕ} {x : α → ℝ} {c : ℕ} :
    ∀ s s', CbInv l₀ k₀ s → (look (cbBody x c) cbFin s).dist (.inl s') ≠ 0 → CbInv l₀ k₀ s' := by
  rintro ⟨l', k, S⟩ s' ⟨hne, hdrop, hkS, hSsub⟩ hd
  simp only at hne hdrop hkS hSsub
  cases l' with
  | nil => exact absurd rfl hne
  | cons a rest =>
  obtain ⟨b, hb⟩ := look_supp hd
  obtain ⟨hlen, hdrop1, htake1⟩ := drop_cons_facts hdrop
  have haS : a ∉ S := fun h => not_mem_take_of_drop hnd hdrop (List.mem_toFinset.1 (hSsub h))
  obtain ⟨h1, h2⟩ := cbUpd_cases a rest k S b
  rw [lookF_cb, h1] at hb
  by_cases hr : rest = []
  · simp [hr] at hb
  simp only [hr, if_false, Sum.inl.injEq] at hb
  subst hb
  have ht : l₀.length - (cbUpd a rest k S b).1.length = l₀.length - (a :: rest).length + 1 := by
    rw [h1]; simp only [List.length_cons]; omega
  refine ⟨by rw [h1]; exact hr, by rw [ht, h1]; exact hdrop1, ?_, ?_⟩
  · rcases h2 with h2 | ⟨hk, h2⟩ <;> rw [h2]
    · exact hkS
    · simp only; rw [Finset.card_insert_of_notMem haS]; omega
  · rw [ht, htake1, List.toFinset_append]
    rcases h2 with h2 | ⟨_, h2⟩ <;> rw [h2]
    · exact hSsub.trans Finset.subset_union_left
    · refine Finset.insert_subset (Finset.mem_union_right _ (by simp)) (hSsub.trans Finset.subset_union_left)

theorem cb_presO {l₀ : List α} {k₀ : ℕ} {x : α → ℝ} {c : ℕ} :
    ∀ s S', CbInv l₀ k₀ s → (look (cbBody x c) cbFin s).dist (.inr S') ≠ 0 → CbOinv l₀ S' := by
  rintro ⟨l', k, S⟩ S' ⟨hne, hdrop, hkS, hSsub⟩ hd
  simp only at hne hdrop hkS hSsub
  cases l' with
  | nil => exact absurd rfl hne
  | cons a rest =>
  obtain ⟨b, hb⟩ := look_supp hd
  obtain ⟨h1, h2⟩ := cbUpd_cases a rest k S b
  rw [lookF_cb, h1] at hb
  by_cases hr : rest = []
  · subst hr
    simp only [if_true, Sum.inr.injEq] at hb
    subst hb
    have hS0 : S ⊆ l₀.toFinset := hSsub.trans (take_sub _)
    rcases h2 with h2 | ⟨_, h2⟩ <;> rw [h2]
    · exact hS0
    · exact Finset.insert_subset (List.mem_toFinset.2 (mem_of_drop hdrop)) hS0
  · simp [hr] at hb

end LoopImpl

section Main

variable {α : Type} [DecidableEq α]

theorem var8_mc : (RM.LE.var (PR 8) : RM.LE (7 + 64)).mc ≤ 5 := by decide

/-- The loop's total constant. -/
def KcbLoop (Ka : ℝ≥0∞) (kk b₀ W Sa C e : ℕ) (addS : LS (7 + 64)) : ℝ≥0∞ :=
  2 * (KcbStep Ka kk b₀ W Sa C e addS + (Kcond kk b₀ (RM.LE.var (PR 8)) W : ℝ≥0∞) +
    (Kcond kk b₀ (RM.LE.var (PR 8)) W : ℝ≥0∞) + (Kcond kk b₀ (RM.LE.var (PR 8)) W : ℝ≥0∞)) +
    (Kcond kk b₀ (RM.LE.var (PR 8)) W : ℝ≥0∞)

set_option maxHeartbeats 2000000 in
/-- **The conditional-Bernoulli loop implements `condBernoulli`.** -/
theorem cbLoop_impl {kk b₀ : ℕ} {apx : RS (7 + 64)} {addS : LS (7 + 64)} {l₀ : List α} {x : α → ℝ} {k₀ c : ℕ}
    {σ₀ : Fin 64 → ℕ} {encS : Finset α → ℕ} {W Sa C : ℕ} {A : ℕ → ℕ → ℕ → ℤ} {Ka : ℝ≥0∞} {e : ℕ}
    (H : CbHyp kk b₀ apx addS l₀ x k₀ c σ₀ encS W Sa C A Ka e) (decS : ℕ → Finset α)
    (hdec : ∀ S, decS (encS S) = S) (hne : l₀ ≠ []) :
    Impl ((cbLoopRS apx addS).den kk b₀ (cbE σ₀ l₀.length encS (l₀, k₀, ∅))) (condBernoulli l₀ x k₀ c)
      (cbOut σ₀ l₀.length k₀ encS) (KcbLoop Ka kk b₀ W Sa C e addS) e := by
  set L := l₀.length with hLdef
  set cnd : RM.LE (7 + 64) := .var (PR 8) with hcnd
  set Kv : ℝ≥0∞ := (Kcond kk b₀ cnd W : ℝ≥0∞) with hKv
  have c0 : ∀ i, cr 0 0 0 0 0 0 0 i ≤ 1 := cr_le_one (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  -- sizes of the encodings
  have hWE : ∀ s, CbInv l₀ k₀ s → msz (cbE σ₀ L encS s) ≤ W := by
    rintro ⟨l', k, S⟩ ⟨_, _, hkS, hSsub⟩
    simp only at hkS hSsub
    exact msz_st _ c0 σ₀ _ k _ 1 H.h0 ((Nat.size_le_size (by omega)).trans H.hLW)
      ((Nat.size_le_size (by omega)).trans H.hkW) (H.hSW _ (hSsub.trans (take_sub _))) le_rfl H.h1
  have hWO : ∀ S, CbOinv l₀ S → msz (cbOut σ₀ L k₀ encS S) ≤ W := fun S hS =>
    msz_st _ c0 σ₀ _ _ _ 0 H.h0 ((Nat.size_le_size (by omega)).trans H.hLW)
      ((Nat.size_le_size (Nat.sub_le _ _)).trans H.hkW) (H.hSW _ hS) (by omega) H.h1
  have hcc : ∀ σ : Fin (7 + 64) → ℕ, msz σ ≤ W →
      ((condC kk b₀ cnd σ + 2 * opc kk (bitsE b₀ cnd σ) : ℕ) : ℝ≥0∞) ≤ Kv := fun σ h => by
    rw [hKv]; exact_mod_cast cond_cost_le kk b₀ cnd var8_mc h
  -- decoding
  let dE : (Fin (7 + 64) → ℕ) → List α × ℕ × Finset α := fun σ => (l₀.drop (σ (PR 5)), σ (PR 6), decS (σ (PR 7)))
  let dOut : (Fin (7 + 64) → ℕ) → Finset α := fun σ => decS (σ (PR 7))
  have hdE : ∀ s, CbInv l₀ k₀ s → dE (cbE σ₀ L encS s) = s := by
    rintro ⟨l', k, S⟩ ⟨_, hdrop, _, _⟩
    simp only [dE, cbE, Fin.append_right, stP_5, stP_6, stP_7, hdec]
    simp only at hdrop
    rw [hdrop]
  have hdOut : ∀ S, dOut (cbOut σ₀ L k₀ encS S) = S := fun S => by
    simp only [dOut, cbOut, Fin.append_right, stP_7, hdec]
  have hcE : ∀ s, cnd.eval (cbE σ₀ L encS s) ≠ 0 := fun s => by
    simp only [hcnd, cbE, eval_PR, stP_8]; omega
  have hcOut : ∀ S, cnd.eval (cbOut σ₀ L k₀ encS S) = 0 := fun S => by
    simp only [hcnd, cbOut, eval_PR, stP_8]
  -- the step with the loop's test
  have hstep : ∀ s, CbInv l₀ k₀ s → Impl (Rand.bind ((cbStepRS apx addS).den kk b₀ (cbE σ₀ L encS s)) fun σ' =>
      Rand.bind (Rand.work (condC kk b₀ cnd σ') 0) fun _ => Rand.pure σ') (look (cbBody x c) cbFin s)
      (Sum.elim (cbE σ₀ L encS) (cbOut σ₀ L k₀ encS)) (KcbStep Ka kk b₀ W Sa C e addS + Kv) e := by
    intro s hs
    refine Impl.cond_tail' (cbStep_impl H s hs) (condC kk b₀ cnd) (fun b hb => ?_)
    rcases b with s' | S'
    · exact le_trans (by exact_mod_cast Nat.le_add_right _ _) (hcc _ (hWE s' (cb_pres H.hnd s s' hs hb)))
    · exact le_trans (by exact_mod_cast Nat.le_add_right _ _) (hcc _ (hWO S' (cb_presO s S' hs hb)))
  have hov : ∀ s, CbInv l₀ k₀ s →
      (2 * opc kk (bitsE b₀ cnd (cbE σ₀ L encS s)) : ℝ≥0∞) ≤ Kv * ((look (cbBody x c) cbFin s).cost e + 1) := by
    intro s hs
    refine le_trans ?_ (le_mul_of_one_le_right' le_add_self)
    refine le_trans ?_ (hcc _ (hWE s hs))
    push_cast; exact le_add_self
  have hovOut : ∀ S, CbOinv l₀ S → (2 * opc kk (bitsE b₀ cnd (cbOut σ₀ L k₀ encS S)) : ℝ≥0∞) ≤ Kv := by
    intro S hS
    refine le_trans ?_ (hcc _ (hWO S hS))
    push_cast; exact le_add_self
  have hcost : ∀ s, CbInv l₀ k₀ s → 1 ≤ (look (cbBody x c) cbFin s).cost e := by
    rintro ⟨l', k, S⟩ ⟨hne', _, _, _⟩
    simp only at hne'
    cases l' with
    | nil => exact absurd rfl hne'
    | cons a rest => rw [look_cons_cost]; exact one_le_realCoin_cost _ H.hc e
  have hs₀ : CbInv l₀ k₀ (l₀, k₀, ∅) := ⟨hne, by simp, by simp, by simp⟩
  have hiter := RS.impl_loop_inv' (e := e) kk b₀ cnd (cbStepRS apx addS) (look (cbBody x c) cbFin) (CbInv l₀ k₀)
    (cb_pres H.hnd) (CbOinv l₀) cb_presO (cbE σ₀ L encS) (cbOut σ₀ L k₀ encS) dE hdE dOut hdOut hcE hcOut
    (KcbStep Ka kk b₀ W Sa C e addS + Kv) Kv Kv hstep hov hovOut hcost (l₀, k₀, ∅) hs₀
  have hw : (condC kk b₀ cnd (cbE σ₀ L encS (l₀, k₀, ∅)) : ℝ≥0∞) ≤ Kv :=
    le_trans (by exact_mod_cast Nat.le_add_right _ _) (hcc _ (hWE _ hs₀))
  have hloop := Impl.work_left (condC kk b₀ cnd (cbE σ₀ L encS (l₀, k₀, ∅))) hiter hw
  have hlook := condBernoulli_look l₀ x k₀ c
  have hfin := Impl.congr_law hloop (r := condBernoulli l₀ x k₀ c) hlook.1 (hlook.2 e).le
  exact hfin

end Main

end

end FullParams

end RegularSampling
