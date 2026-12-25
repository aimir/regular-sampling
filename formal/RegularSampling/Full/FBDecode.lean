/-
  M5, switching samplers: decoding a uniform index into a pairing array (the machine side of `PairDecode`).

  The pairing is kept as a packed array `PI = arr (M + 1) π M`, unpaired points being the fixed points. A round scans
  for the first unpaired point `p` and for the `(R mod K)`-th unpaired point `q ≠ p`, pairs them, and divides `R` by
  `K` (`K = M − 1 − 2k` in round `k`). After `M / 2` rounds the array holds `dec (M/2) id (range M) r`.
-/
import RegularSampling.Full.FBKit
import RegularSampling.Graph.PairUnif

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp PairDec

noncomputable section

/-! ### Scans against finite sets -/

theorem count_congr_lt {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] {x : ℕ} (h : ∀ t < x, p t ↔ q t) :
    Nat.count p x = Nat.count q x := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.count_succ, Nat.count_succ, ih (fun t ht => h t (by omega))]
    by_cases hp : p x
    · simp [hp, (h x (by omega)).1 hp]
    · have : ¬ q x := fun hq => hp ((h x (by omega)).2 hq)
      simp [hp, this]

/-- **A scan's selection is the set's `j`-th element**, if the predicate describes `S ⊆ [0, M)` below `M`. -/
theorem scSel_eq_sel {pr : ℕ → Bool} {S : Finset ℕ} {M j : ℕ} (hpr : ∀ t < M, pr t = true ↔ t ∈ S)
    (hS : ∀ x ∈ S, x < M) (hj : j < S.card) : scSel pr j M = sel S j := by
  have hc : Nat.count (fun t => pr t = true) M = S.card := by
    rw [count_congr_lt hpr, count_mem_of_bound S hS]
  unfold scSel
  rw [if_pos (by rw [hc]; exact hj)]
  rw [← hc] at hj
  obtain ⟨hx, hpx, hcx⟩ := nth_spec _ hj
  set x := Nat.nth (fun t => pr t = true) j
  have hxS : x ∈ S := (hpr x hx).1 hpx
  have : Nat.count (· ∈ S) x = j := by
    rw [← hcx]; exact (count_congr_lt (fun t ht => hpr t (by omega))).symm
  rw [sel, ← this, Nat.nth_count hxS]

theorem count_scan_eq {pr : ℕ → Bool} {S : Finset ℕ} {M : ℕ} (hpr : ∀ t < M, pr t = true ↔ t ∈ S)
    (hS : ∀ x ∈ S, x < M) : Nat.count (fun t => pr t = true) M = S.card := by
  rw [count_congr_lt hpr, count_mem_of_bound S hS]

/-! ### The rounds on maps of `ℕ` -/

/-- The unpaired points of `π` below `M`. -/
def unp (M : ℕ) (π : ℕ → ℕ) : Finset ℕ := (Finset.range M).filter fun t => π t = t

/-- A round on `(π, R)`. -/
def rnd (M : ℕ) (x : (ℕ → ℕ) × ℕ) : (ℕ → ℕ) × ℕ := ((step (x.1, unp M x.1, x.2)).1, (step (x.1, unp M x.1, x.2)).2.2)

/-- Maps sending `[0, M)` into itself. -/
def Below (M : ℕ) (π : ℕ → ℕ) : Prop := ∀ t < M, π t < M

theorem step_eq (π : ℕ → ℕ) (S : Finset ℕ) (r : ℕ) :
    step (π, S, r) = (Function.update (Function.update π (sel S 0) (sel (S.erase (sel S 0)) (r % (S.erase (sel S 0)).card)))
      (sel (S.erase (sel S 0)) (r % (S.erase (sel S 0)).card)) (sel S 0),
      (S.erase (sel S 0)).erase (sel (S.erase (sel S 0)) (r % (S.erase (sel S 0)).card)),
      r / (S.erase (sel S 0)).card) := rfl

/-- The two points of a round, for `|S| ≥ 2`. -/
theorem step_pts {S : Finset ℕ} (h2 : 2 ≤ S.card) (r : ℕ) :
    sel S 0 ∈ S ∧ sel (S.erase (sel S 0)) (r % (S.erase (sel S 0)).card) ∈ S.erase (sel S 0) := by
  have hp : sel S 0 ∈ S := sel_mem (by omega)
  refine ⟨hp, sel_mem (Nat.mod_lt _ ?_)⟩
  rw [Finset.card_erase_of_mem hp]; omega

theorem step_unp {M : ℕ} {π : ℕ → ℕ} (r : ℕ) (h2 : 2 ≤ (unp M π).card) :
    (step (π, unp M π, r)).2.1 = unp M (step (π, unp M π, r)).1 := by
  obtain ⟨hp, hq⟩ := step_pts h2 r
  rw [step_eq]
  set p := sel (unp M π) 0
  set q := sel ((unp M π).erase p) (r % ((unp M π).erase p).card)
  have hqp : q ≠ p := (Finset.mem_erase.1 hq).1
  ext t
  simp only [unp, Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
  by_cases htq : t = q
  · subst htq; simp [Function.update_self, hqp.symm]
  by_cases htp : t = p
  · subst htp; simp [Function.update_of_ne hqp.symm, Function.update_self, hqp]
  simp [Function.update_of_ne htq, Function.update_of_ne htp, htq, htp]

theorem step_below {M : ℕ} {π : ℕ → ℕ} (r : ℕ) (h2 : 2 ≤ (unp M π).card) (hπ : Below M π) :
    Below M (step (π, unp M π, r)).1 := by
  obtain ⟨hp, hq⟩ := step_pts h2 r
  rw [step_eq]
  set p := sel (unp M π) 0
  set q := sel ((unp M π).erase p) (r % ((unp M π).erase p).card)
  have hpM : p < M := by have := hp; simp only [unp, Finset.mem_filter, Finset.mem_range] at this; exact this.1
  have hqM : q < M := by
    have := Finset.mem_of_mem_erase hq; simp only [unp, Finset.mem_filter, Finset.mem_range] at this; exact this.1
  intro t ht
  simp only [Function.update_apply]
  split_ifs
  · exact hpM
  · exact hqM
  · exact hπ t ht

theorem card_step {S : Finset ℕ} (h2 : 2 ≤ S.card) (r : ℕ) : (step (π, S, r)).2.1.card = S.card - 2 := by
  obtain ⟨hp, hq⟩ := step_pts h2 r
  rw [step_eq]
  simp only
  rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem hp]; omega

theorem card_erase_sel {S : Finset ℕ} (h2 : 2 ≤ S.card) : (S.erase (sel S 0)).card = S.card - 1 := by
  rw [Finset.card_erase_of_mem (sel_mem (by omega))]

/-- **Rounds iterate the decoding.** -/
theorem iter_rnd {M : ℕ} : ∀ (m : ℕ) (π : ℕ → ℕ) (r : ℕ), (unp M π).card = 2 * m →
    dec m π (unp M π) r = ((rnd M)^[m] (π, r)).1
  | 0, _, _, _ => rfl
  | m + 1, π, r, hc => by
    rw [dec_succ, Function.iterate_succ_apply]
    have h2 : 2 ≤ (unp M π).card := by omega
    rw [step_unp r h2]
    refine iter_rnd m _ _ ?_
    rw [← step_unp r h2, card_step h2, hc]; omega

theorem below_iter_rnd {M : ℕ} : ∀ (k : ℕ) (π : ℕ → ℕ) (r : ℕ), 2 * k ≤ (unp M π).card → Below M π →
    Below M ((rnd M)^[k] (π, r)).1 ∧ (unp M ((rnd M)^[k] (π, r)).1).card = (unp M π).card - 2 * k
  | 0, _, _, _, h => ⟨h, by simp⟩
  | k + 1, π, r, hc, h => by
    rw [Function.iterate_succ_apply]
    have h2 : 2 ≤ (unp M π).card := by omega
    have hb := step_below r h2 h
    have hcs : (unp M (rnd M (π, r)).1).card = (unp M π).card - 2 := by
      show (unp M (step (π, unp M π, r)).1).card = _
      rw [← step_unp r h2, card_step h2]
    obtain ⟨h1, h3⟩ := below_iter_rnd k (rnd M (π, r)).1 (rnd M (π, r)).2 (by rw [hcs]; omega) hb
    exact ⟨h1, by rw [h3, hcs]; omega⟩

theorem unp_id (M : ℕ) : unp M id = Finset.range M := by
  ext t; simp [unp]


/-! ### The decoding program -/

/-- The decoding's registers: the number of points, the base, the pairing array, the index, the modulus, the two points, the scan's index, count, target, selection and bit, two temporaries, the power, a spare. -/
def dS (m b pa r k p q i c j s bt t1 pw t2 x : ℕ) : Fin 16 → ℕ := ![m, b, pa, r, k, p, q, i, c, j, s, bt, t1, pw, t2, x]

section dSLemmas
variable (m b pa r k p q i c j s bt t1 pw t2 x v : ℕ)
@[simp] theorem dS_0 : dS m b pa r k p q i c j s bt t1 pw t2 x 0 = m := rfl
@[simp] theorem dS_1 : dS m b pa r k p q i c j s bt t1 pw t2 x 1 = b := rfl
@[simp] theorem dS_2 : dS m b pa r k p q i c j s bt t1 pw t2 x 2 = pa := rfl
@[simp] theorem dS_3 : dS m b pa r k p q i c j s bt t1 pw t2 x 3 = r := rfl
@[simp] theorem dS_4 : dS m b pa r k p q i c j s bt t1 pw t2 x 4 = k := rfl
@[simp] theorem dS_5 : dS m b pa r k p q i c j s bt t1 pw t2 x 5 = p := rfl
@[simp] theorem dS_6 : dS m b pa r k p q i c j s bt t1 pw t2 x 6 = q := rfl
@[simp] theorem dS_7 : dS m b pa r k p q i c j s bt t1 pw t2 x 7 = i := rfl
@[simp] theorem dS_8 : dS m b pa r k p q i c j s bt t1 pw t2 x 8 = c := rfl
@[simp] theorem dS_9 : dS m b pa r k p q i c j s bt t1 pw t2 x 9 = j := rfl
@[simp] theorem dS_10 : dS m b pa r k p q i c j s bt t1 pw t2 x 10 = s := rfl
@[simp] theorem dS_11 : dS m b pa r k p q i c j s bt t1 pw t2 x 11 = bt := rfl
@[simp] theorem dS_12 : dS m b pa r k p q i c j s bt t1 pw t2 x 12 = t1 := rfl
@[simp] theorem dS_13 : dS m b pa r k p q i c j s bt t1 pw t2 x 13 = pw := rfl
@[simp] theorem dS_14 : dS m b pa r k p q i c j s bt t1 pw t2 x 14 = t2 := rfl
@[simp] theorem dS_15 : dS m b pa r k p q i c j s bt t1 pw t2 x 15 = x := rfl
@[simp] theorem dS_u0 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 0 v = dS v b pa r k p q i c j s bt t1 pw t2 x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u1 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 1 v = dS m v pa r k p q i c j s bt t1 pw t2 x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u2 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 2 v = dS m b v r k p q i c j s bt t1 pw t2 x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u3 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 3 v = dS m b pa v k p q i c j s bt t1 pw t2 x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u4 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 4 v = dS m b pa r v p q i c j s bt t1 pw t2 x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u5 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 5 v = dS m b pa r k v q i c j s bt t1 pw t2 x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u6 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 6 v = dS m b pa r k p v i c j s bt t1 pw t2 x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u7 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 7 v = dS m b pa r k p q v c j s bt t1 pw t2 x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u8 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 8 v = dS m b pa r k p q i v j s bt t1 pw t2 x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u9 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 9 v = dS m b pa r k p q i c v s bt t1 pw t2 x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u10 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 10 v = dS m b pa r k p q i c j v bt t1 pw t2 x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u11 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 11 v = dS m b pa r k p q i c j s v t1 pw t2 x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u12 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 12 v = dS m b pa r k p q i c j s bt v pw t2 x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u13 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 13 v = dS m b pa r k p q i c j s bt t1 v t2 x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u14 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 14 v = dS m b pa r k p q i c j s bt t1 pw v x := by
  funext j; fin_cases j <;> rfl
@[simp] theorem dS_u15 : Function.update (dS m b pa r k p q i c j s bt t1 pw t2 x) 15 v = dS m b pa r k p q i c j s bt t1 pw t2 v := by
  funext j; fin_cases j <;> rfl
end dSLemmas


/-- `bt := [PI[i] = i]`. -/
def fixP : LS 16 := .seq (getL 12 2 1 7 13) (.seq (.assign 11 (eeq (ev 12) (ev 7))) (.assign 12 (ec 0)))

/-- `bt := [PI[i] = i ∧ i ≠ p]`. -/
def fixQ : LS 16 :=
  .seq (getL 12 2 1 7 13) (.seq (.assign 11 (emul (eeq (ev 12) (ev 7)) (ene (ev 7) (ev 5)))) (.assign 12 (ec 0)))

/-- The predicates of the two scans. -/
def prP (pa b : ℕ) (t : ℕ) : Bool := decide (pa / b ^ t % b = t)
def prQ (pa b p : ℕ) (t : ℕ) : Bool := decide (pa / b ^ t % b = t ∧ t ≠ p)

theorem exec_fixP (m b pa r k p q i c j s t2 x : ℕ) :
    fixP.exec (dS m b pa r k p q i c j s 0 0 0 t2 x) = dS m b pa r k p q i c j s (prP pa b i).toNat 0 0 t2 x := by
  simp only [fixP, LS.exec]
  rw [exec_getL 12 2 1 7 13 (by decide) (by decide) (by decide) (by decide) _ (by simp)]
  simp only [dS_u12, dS_u11, eeq_eval, ev_eval, dS_12, dS_7, ec_eval, prP, dS_2, dS_1]
  congr 1

theorem exec_fixQ (m b pa r k p q i c j s t2 x : ℕ) :
    fixQ.exec (dS m b pa r k p q i c j s 0 0 0 t2 x) = dS m b pa r k p q i c j s (prQ pa b p i).toNat 0 0 t2 x := by
  simp only [fixQ, LS.exec]
  rw [exec_getL 12 2 1 7 13 (by decide) (by decide) (by decide) (by decide) _ (by simp)]
  simp only [dS_u12, dS_u11, emul_eval, eeq_eval, ene_eval, ev_eval, dS_12, dS_7, dS_5, ec_eval, prQ, dS_2, dS_1]
  congr 1
  by_cases h1 : pa / b ^ i % b = i <;> by_cases h2 : i = p <;> simp [h1, h2]

/-- One round. -/
def dround : LS 16 :=
  .seq (.assign 9 (ec 0)) (.seq (scanL fixP 7 8 9 10 11 0) (.seq (.assign 5 (ev 10))
  (.seq (.assign 9 (emod (ev 3) (ev 4))) (.seq (.assign 3 (ediv (ev 3) (ev 4)))
  (.seq (scanL fixQ 7 8 9 10 11 0) (.seq (.assign 6 (ev 10))
  (.seq (setL 2 1 5 6 13) (.seq (setL 2 1 6 5 13) (.seq (.assign 4 (esub (ev 4) (ec 2)))
  (.seq (.assign 5 (ec 0)) (.seq (.assign 6 (ec 0)) (.seq (.assign 7 (ec 0)) (.seq (.assign 8 (ec 0))
  (.seq (.assign 9 (ec 0)) (.assign 10 (ec 0))))))))))))))))

theorem scSt_dS (m b pa r k p q i c j s bt t1 pw t2 x cv sv t : ℕ) :
    scSt (dS m b pa r k p q i c j s bt t1 pw t2 x) 7 8 10 cv sv t = dS m b pa r k p q t cv j sv bt t1 pw t2 x := by
  simp [scSt]

theorem exec_seq' {a : ℕ} (s₁ s₂ : LS a) (σ : Fin a → ℕ) : (LS.seq s₁ s₂).exec σ = s₂.exec (s₁.exec σ) := rfl
theorem exec_assign' {a : ℕ} (i : Fin a) (e : RM.LE a) (σ : Fin a → ℕ) :
    (LS.assign i e).exec σ = Function.update σ i (e.eval σ) := rfl

/-- **A round of decoding.** -/
theorem exec_dround (M : ℕ) (π : ℕ → ℕ) (r : ℕ) (h2 : 2 ≤ (unp M π).card) (hπ : Below M π) (x i c s : ℕ) :
    dround.exec (dS M (M + 1) (arr (M + 1) π M) r ((unp M π).card - 1) 0 0 i c 0 s 0 0 0 0 x) =
      dS M (M + 1) (arr (M + 1) (rnd M (π, r)).1 M) (rnd M (π, r)).2 ((unp M π).card - 1 - 2) 0 0 0 0 0 0 0 0 0 0
        x := by
  set U := unp M π with hU
  set K := U.card - 1 with hKdef
  set B := M + 1 with hB
  set PA := arr B π M with hPA
  have hent : ∀ t < M, π t < B := fun t ht => by have := hπ t ht; omega
  have hget : ∀ t < M, PA / B ^ t % B = π t := fun t ht => arr_get hent ht
  have hUM : ∀ y ∈ U, y < M := fun y hy => by
    simp only [hU, unp, Finset.mem_filter, Finset.mem_range] at hy; exact hy.1
  have hprP : ∀ t < M, prP PA B t = true ↔ t ∈ U := fun t ht => by
    simp [prP, hget t ht, hU, unp, ht]
  set p := sel U 0 with hp
  have hpU : p ∈ U := sel_mem (by omega)
  have hpM : p < M := hUM p hpU
  have hTc : (U.erase p).card = K := card_erase_sel h2
  have hK0 : 0 < K := by omega
  have hsp : scSel (prP PA B) 0 M = p := scSel_eq_sel hprP hUM (by omega)
  have hprQ : ∀ t < M, prQ PA B p t = true ↔ t ∈ U.erase p := fun t ht => by
    simp only [prQ, decide_eq_true_eq, hget t ht, Finset.mem_erase]
    rw [← hprP t ht]; simp [prP, hget t ht]; tauto
  set q := sel (U.erase p) (r % K) with hq
  have hqU : q ∈ U.erase p := sel_mem (by rw [hTc]; exact Nat.mod_lt _ hK0)
  have hqM : q < M := hUM q (Finset.mem_of_mem_erase hqU)
  have hsq : scSel (prQ PA B p) (r % K) M = q :=
    scSel_eq_sel hprQ (fun y hy => hUM y (Finset.mem_of_mem_erase hy)) (by rw [hTc]; exact Nat.mod_lt _ hK0)
  -- the array after the two writes
  have hset1 : PA - PA / B ^ p % B * B ^ p + q * B ^ p = arr B (Function.update π p q) M := by
    rw [hget p hpM, hPA]; exact arr_set hent hpM
  have hent1 : ∀ t < M, Function.update π p q t < B := fun t ht => by
    simp only [Function.update_apply]; split_ifs <;> [omega; exact hent t ht]
  have hset2 : arr B (Function.update π p q) M - arr B (Function.update π p q) M / B ^ q % B * B ^ q + p * B ^ q =
      arr B (Function.update (Function.update π p q) q p) M := by
    rw [arr_get hent1 hqM]; exact arr_set hent1 hqM
  have hrnd : rnd M (π, r) = (Function.update (Function.update π p q) q p, r / K) := by
    simp only [rnd, step_eq, ← hU, ← hp, hTc, ← hq]
  -- the run
  have e2 := exec_scanL (P := fixP) (i := 7) (c := 8) (r := 9) (s := 10) (b := 11) (N := 0) (prP PA B)
    (dS M B PA r K 0 0 i c 0 s 0 0 0 0 x) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp)
    (fun cv sv t => by rw [scSt_dS, exec_fixP, dS_u11])
  rw [scSt_dS] at e2
  simp only [dS_0, dS_9, hsp] at e2
  have e5 := exec_scanL (P := fixQ) (i := 7) (c := 8) (r := 9) (s := 10) (b := 11) (N := 0) (prQ PA B p)
    (dS M B PA (r / K) K p 0 M (Nat.count (fun t => prP PA B t = true) M) (r % K) p 0 0 0 0 x) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by simp)
    (fun cv sv t => by rw [scSt_dS, exec_fixQ, dS_u11])
  rw [scSt_dS] at e5
  simp only [dS_0, dS_9, hsq] at e5
  simp only [dround]
  rw [exec_seq', show (LS.assign 9 (ec 0) : LS 16).exec (dS M B PA r K 0 0 i c 0 s 0 0 0 0 x) =
    dS M B PA r K 0 0 i c 0 s 0 0 0 0 x by simp [LS.exec], exec_seq', e2]
  rw [exec_seq', exec_assign']
  simp only [ev_eval, dS_10, dS_u5]
  rw [exec_seq', exec_assign']
  simp only [emod_eval, ev_eval, dS_3, dS_4, dS_u9]
  rw [exec_seq', exec_assign']
  simp only [ediv_eval, ev_eval, dS_3, dS_4, dS_u3]
  rw [exec_seq', e5]
  rw [exec_seq', exec_assign']
  simp only [ev_eval, dS_10, dS_u6]
  rw [exec_seq', exec_setL 2 1 5 6 13 (by decide) (by decide) (by decide) (by decide) _ (by simp)]
  simp only [dS_2, dS_1, dS_5, dS_6, dS_u2, hset1]
  rw [exec_seq', exec_setL 2 1 6 5 13 (by decide) (by decide) (by decide) (by decide) _ (by simp)]
  simp only [dS_2, dS_1, dS_5, dS_6, dS_u2, hset2]
  simp only [LS.exec, esub_eval, ev_eval, ec_eval, dS_4, dS_u4, dS_u5, dS_u6, dS_u7, dS_u8, dS_u9, dS_u10, hrnd]


/-- `PA := arr B id M` (`PA = Σ t Bᵗ`), then `K := M − 1`. -/
def dinitBody : LS 16 :=
  .seq (.assign 2 (eadd (ev 2) (emul (ev 7) (ev 12)))) (.seq (.assign 12 (emul (ev 12) (ev 1))) (.assign 7 (eadd (ev 7) (ec 1))))

def dinit : LS 16 :=
  .seq (.assign 12 (ec 1)) (.seq (.rep (ev 0) dinitBody) (.seq (.assign 12 (ec 0)) (.seq (.assign 7 (ec 0))
    (.assign 4 (esub (ev 0) (ec 1))))))

theorem arr_succ (B : ℕ) (f : ℕ → ℕ) (L : ℕ) : arr B f (L + 1) = arr B f L + f L * B ^ L := by
  simp [arr, Finset.sum_range_succ]

theorem iter_dinitBody (M B r x : ℕ) : ∀ t, (dinitBody.exec)^[t] (dS M B 0 r 0 0 0 0 0 0 0 0 1 0 0 x) =
    dS M B (arr B id t) r 0 0 0 t 0 0 0 0 (B ^ t) 0 0 x
  | 0 => by simp [arr]
  | t + 1 => by
    rw [Function.iterate_succ_apply', iter_dinitBody M B r x t]
    simp [dinitBody, LS.exec, arr_succ, pow_succ]

theorem exec_dinit (M r x : ℕ) :
    dinit.exec (dS M (M + 1) 0 r 0 0 0 0 0 0 0 0 0 0 0 x) = dS M (M + 1) (arr (M + 1) id M) r (M - 1) 0 0 0 0 0 0 0 0 0 0 x := by
  simp only [dinit, exec_seq', exec_assign', ec_eval, dS_u12]
  rw [show (LS.rep (ev 0) dinitBody).exec (dS M (M + 1) 0 r 0 0 0 0 0 0 0 0 1 0 0 x) =
    (dinitBody.exec)^[M] (dS M (M + 1) 0 r 0 0 0 0 0 0 0 0 1 0 0 x) from rfl, iter_dinitBody]
  simp

/-- **Decoding**: `M / 2` rounds after the identity array, then clear `R` and `K`. -/
def decodeL : LS 16 :=
  .seq dinit (.seq (.rep (ediv (ev 0) (ec 2)) dround) (.seq (.assign 4 (ec 0)) (.assign 3 (ec 0))))

theorem iter_dround (M r x : ℕ) : ∀ k, 2 * k ≤ M →
    (dround.exec)^[k] (dS M (M + 1) (arr (M + 1) id M) r (M - 1) 0 0 0 0 0 0 0 0 0 0 x) =
      dS M (M + 1) (arr (M + 1) ((rnd M)^[k] (id, r)).1 M) ((rnd M)^[k] (id, r)).2 (M - 1 - 2 * k)
        0 0 0 0 0 0 0 0 0 0 x
  | 0, _ => by simp
  | k + 1, hk => by
    rw [Function.iterate_succ_apply', iter_dround M r x k (by omega)]
    obtain ⟨hb, hc⟩ := below_iter_rnd (M := M) k id r (by rw [unp_id, Finset.card_range]; omega)
      (fun t ht => ht)
    rw [unp_id, Finset.card_range] at hc
    have h2 : 2 ≤ (unp M ((rnd M)^[k] (id, r)).1).card := by rw [hc]; omega
    have e := exec_dround M _ ((rnd M)^[k] (id, r)).2 h2 hb x 0 0 0
    rw [hc] at e
    rw [show M - 1 - 2 * k = M - 2 * k - 1 by omega, e, Function.iterate_succ_apply']
    congr 1; omega

/-- **The decoding program's result.** -/
theorem exec_decodeL (M r x : ℕ) (hM : Even M) :
    decodeL.exec (dS M (M + 1) 0 r 0 0 0 0 0 0 0 0 0 0 0 x) =
      dS M (M + 1) (arr (M + 1) (dec (M / 2) id (Finset.range M) r) M) 0 0 0 0 0 0 0 0 0 0 0 0 x := by
  simp only [decodeL, exec_seq', exec_dinit]
  rw [show (LS.rep (ediv (ev 0) (ec 2)) dround).exec (dS M (M + 1) (arr (M + 1) id M) r (M - 1) 0 0 0 0 0 0 0 0 0 0 x)
    = (dround.exec)^[M / 2] (dS M (M + 1) (arr (M + 1) id M) r (M - 1) 0 0 0 0 0 0 0 0 0 0 x) from rfl,
    iter_dround M r x (M / 2) (by omega)]
  rw [← unp_id, iter_rnd (M / 2) id r (by rw [unp_id, Finset.card_range]; obtain ⟨j, hj⟩ := hM; omega)]
  simp only [exec_assign', ec_eval, dS_u3, dS_u4]


/-! ### Operation counts and bits of decoding -/

theorem npair_le : ∀ k, npair k ≤ (k + 1) ^ k
  | 0 => by simp [npair]
  | 1 => by simp [npair]
  | k + 2 => by
    rw [npair]
    have ih := npair_le k
    calc (k + 1) * npair k ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ ih
      _ ≤ (k + 3) * (k + 3) ^ (k + 1) := Nat.mul_le_mul (by omega)
          ((Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = (k + 2 + 1) ^ (k + 2) := by ring

/-- The value bound of decoding. -/
def dV (M : ℕ) : ℕ := (M + 1) ^ (M + 1)

theorem le_dV {M t : ℕ} (ht : t ≤ M + 1) : t ≤ dV M :=
  ht.trans (by unfold dV; exact Nat.le_self_pow (by omega) _ |>.trans' (by simp))

theorem pow_le_dV {M t : ℕ} (ht : t ≤ M + 1) : (M + 1) ^ t ≤ dV M := Nat.pow_le_pow_right (by omega) ht

theorem arr_le_dV {M : ℕ} {f : ℕ → ℕ} (hf : ∀ t < M, f t < M + 1) : arr (M + 1) f M ≤ dV M :=
  (arr_le hf (by omega)).le.trans (pow_le_dV (by omega))

theorem set_le_dV {M : ℕ} {f : ℕ → ℕ} (hf : ∀ t < M, f t < M + 1) {t v : ℕ} (ht : t < M) (hv : v < M + 1) :
    arr (M + 1) f M + v * (M + 1) ^ t ≤ dV M := by
  have h1 := arr_le hf (by omega : 1 ≤ M + 1)
  have h2 : v * (M + 1) ^ t ≤ M * (M + 1) ^ M :=
    Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) ht.le)
  unfold dV
  rw [pow_succ]
  nlinarith

theorem mod_le_dV (M y : ℕ) : y % (M + 1) ≤ dV M := (Nat.mod_lt _ (by omega)).le.trans (le_dV le_rfl)

theorem one_le_size_dV (M : ℕ) : 1 ≤ Nat.size (dV M) := by
  have : 1 ≤ dV M := le_dV (by omega : 1 ≤ M + 1)
  exact Nat.size_pos.2 this

/-- Register bounds of decoding states. -/
theorem msz_dS_le {M m b pa r k p q i c j s bt t1 pw t2 x : ℕ}
    (h : ∀ v ∈ [m, b, pa, r, k, p, q, i, c, j, s, bt, t1, pw, t2, x], v ≤ dV M) :
    msz (dS m b pa r k p q i c j s bt t1 pw t2 x) ≤ Nat.size (dV M) := by
  apply msz_le_size_of_le
  intro k'
  fin_cases k' <;> simp only [dS] <;> exact h _ (by simp)

theorem toNat_le_dV (M : ℕ) (b : Bool) : b.toNat ≤ dV M := (Bool.toNat_le _).trans (le_dV (by omega))

/-- Closing register bounds of decoding states. -/
macro "dvtac" : tactic => `(tactic| (intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv; rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> (subst h; first | omega | exact mod_le_dV _ _ | exact toNat_le_dV _ _ | assumption)))

/-- The predicate scan of `p`, as a run. -/
theorem run_fixP (M : ℕ) {pa r k p c j s t x : ℕ} (hpa : pa ≤ dV M) (hr : r ≤ dV M) (hk : k ≤ M) (hp : p ≤ M)
    (hc : c ≤ M) (hj : j ≤ dV M) (hs : s ≤ M) (hx : x ≤ dV M) (ht : t ≤ M) :
    LS.Run fixP (dS M (M + 1) pa r k p 0 t c j s 0 0 0 0 x)
      (dS M (M + 1) pa r k p 0 t c j s (prP pa (M + 1) t).toNat 0 0 0 x) (12 * M + 60) (Nat.size (dV M)) := by
  have hW1 := one_le_size_dV M
  have hMV : M + 1 ≤ dV M := le_dV le_rfl
  have h1 := LS.Run.getL 12 2 1 7 13 (by decide) (by decide) (by decide) (by decide)
    (σ := dS M (M + 1) pa r k p 0 t c j s 0 0 0 0 x)
    (by simp) (msz_dS_le (by dvtac)) hW1 (by simp only [dS_1, dS_7]; exact Nat.size_le_size (pow_le_dV (by omega)))
  simp only [dS_2, dS_1, dS_7, dS_u12] at h1
  have h2 := LS.Run.assign (W := Nat.size (dV M)) 11 (eeq (ev 12) (ev 7))
    (σ := dS M (M + 1) pa r k p 0 t c j s 0 (pa / (M + 1) ^ t % (M + 1)) 0 0 x) (msz_dS_le (by dvtac))
  simp only [eeq_eval, ev_eval, dS_12, dS_7, dS_u11] at h2
  have h3 := LS.Run.assign (W := Nat.size (dV M)) 12 (ec 0)
    (σ := dS M (M + 1) pa r k p 0 t c j s (decide (pa / (M + 1) ^ t % (M + 1) = t)).toNat
      (pa / (M + 1) ^ t % (M + 1)) 0 0 x) (msz_dS_le (by dvtac))
  simp only [ec_eval, dS_u12] at h3
  refine ((h1.seq (h2.seq h3)).congr_out (by simp [prP])).mono ?_ le_rfl
  simp only [eeq, eeqz, epos, elt, eadd, esub, ev, ec, RM.LE.steps]
  omega

/-- The predicate scan of `q`, as a run. -/
theorem run_fixQ (M : ℕ) {pa r k p c j s t x : ℕ} (hpa : pa ≤ dV M) (hr : r ≤ dV M) (hk : k ≤ M) (hp : p ≤ M)
    (hc : c ≤ M) (hj : j ≤ dV M) (hs : s ≤ M) (hx : x ≤ dV M) (ht : t ≤ M) :
    LS.Run fixQ (dS M (M + 1) pa r k p 0 t c j s 0 0 0 0 x)
      (dS M (M + 1) pa r k p 0 t c j s (prQ pa (M + 1) p t).toNat 0 0 0 x) (12 * M + 80) (Nat.size (dV M)) := by
  have hW1 := one_le_size_dV M
  have hMV : M + 1 ≤ dV M := le_dV le_rfl
  have h1 := LS.Run.getL 12 2 1 7 13 (by decide) (by decide) (by decide) (by decide)
    (σ := dS M (M + 1) pa r k p 0 t c j s 0 0 0 0 x)
    (by simp) (msz_dS_le (by dvtac)) hW1 (by simp only [dS_1, dS_7]; exact Nat.size_le_size (pow_le_dV (by omega)))
  simp only [dS_2, dS_1, dS_7, dS_u12] at h1
  have h2 := LS.Run.assign (W := Nat.size (dV M)) 11 (emul (eeq (ev 12) (ev 7)) (ene (ev 7) (ev 5)))
    (σ := dS M (M + 1) pa r k p 0 t c j s 0 (pa / (M + 1) ^ t % (M + 1)) 0 0 x) (msz_dS_le (by dvtac))
  simp only [emul_eval, eeq_eval, ene_eval, ev_eval, dS_12, dS_7, dS_5, dS_u11] at h2
  have h3 := LS.Run.assign (W := Nat.size (dV M)) 12 (ec 0)
    (σ := dS M (M + 1) pa r k p 0 t c j s ((decide (pa / (M + 1) ^ t % (M + 1) = t)).toNat * (decide (t ≠ p)).toNat)
      (pa / (M + 1) ^ t % (M + 1)) 0 0 x)
    (msz_dS_le (by
      intro v hv; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
        first | omega | exact mod_le_dV _ _ | assumption | skip
      refine le_trans ?_ (le_dV (M := M) (t := 1) (by omega))
      by_cases h1 : pa / (M + 1) ^ t % (M + 1) = t <;> by_cases h2 : t = p <;> simp [h1, h2]))
  simp only [ec_eval, dS_u12] at h3
  have e : dS M (M + 1) pa r k p 0 t c j s ((decide (pa / (M + 1) ^ t % (M + 1) = t)).toNat * (decide (t ≠ p)).toNat)
      0 0 0 x = dS M (M + 1) pa r k p 0 t c j s (prQ pa (M + 1) p t).toNat 0 0 0 x := by
    congr 1
    by_cases h1 : pa / (M + 1) ^ t % (M + 1) = t <;> by_cases h2 : t = p <;> simp [prQ, h1, h2]
  refine ((h1.seq (h2.seq h3)).congr_out e).mono ?_ le_rfl
  simp only [emul, ene, eeq, eeqz, epos, elt, eadd, esub, ev, ec, RM.LE.steps]
  omega

/-- **A round of decoding, as a run.** -/
theorem run_dround (M : ℕ) (π : ℕ → ℕ) (r : ℕ) (h2 : 2 ≤ (unp M π).card) (hπ : Below M π) (x i c s : ℕ)
    (hr : r ≤ dV M) (hx : x ≤ dV M) (hi : i ≤ M) (hc : c ≤ M) (hs : s ≤ M) :
    LS.Run dround (dS M (M + 1) (arr (M + 1) π M) r ((unp M π).card - 1) 0 0 i c 0 s 0 0 0 0 x)
      (dS M (M + 1) (arr (M + 1) (rnd M (π, r)).1 M) (rnd M (π, r)).2 ((unp M π).card - 1 - 2) 0 0 0 0 0 0 0 0 0 0 x)
      (400 * (M + 1) * (M + 1)) (Nat.size (dV M)) := by
  set U := unp M π with hU
  set K := U.card - 1 with hKdef
  set PA := arr (M + 1) π M with hPA
  have hW1 := one_le_size_dV M
  have hMV : M + 1 ≤ dV M := le_dV le_rfl
  have hent : ∀ t < M, π t < M + 1 := fun t ht => by have := hπ t ht; omega
  have hget : ∀ t < M, PA / (M + 1) ^ t % (M + 1) = π t := fun t ht => arr_get hent ht
  have hUM : ∀ y ∈ U, y < M := fun y hy => by
    simp only [hU, unp, Finset.mem_filter, Finset.mem_range] at hy; exact hy.1
  have hUc : U.card ≤ M := by
    have := Finset.card_le_card (show U ⊆ Finset.range M from fun y hy => Finset.mem_range.2 (hUM y hy))
    simpa using this
  have hKM : K ≤ M := by omega
  have hPAV : PA ≤ dV M := arr_le_dV hent
  have hprP : ∀ t < M, prP PA (M + 1) t = true ↔ t ∈ U := fun t ht => by
    simp [prP, hget t ht, hU, unp, ht]
  set p := sel U 0 with hp
  have hpU : p ∈ U := sel_mem (by omega)
  have hpM : p < M := hUM p hpU
  have hTc : (U.erase p).card = K := card_erase_sel h2
  have hK0 : 0 < K := by omega
  have hsp : scSel (prP PA (M + 1)) 0 M = p := scSel_eq_sel hprP hUM (by omega)
  have hprQ : ∀ t < M, prQ PA (M + 1) p t = true ↔ t ∈ U.erase p := fun t ht => by
    simp only [prQ, decide_eq_true_eq, hget t ht, Finset.mem_erase]
    rw [← hprP t ht]; simp [prP, hget t ht]; tauto
  set q := sel (U.erase p) (r % K) with hq
  have hqU : q ∈ U.erase p := sel_mem (by rw [hTc]; exact Nat.mod_lt _ hK0)
  have hqM : q < M := hUM q (Finset.mem_of_mem_erase hqU)
  have hsq : scSel (prQ PA (M + 1) p) (r % K) M = q :=
    scSel_eq_sel hprQ (fun y hy => hUM y (Finset.mem_of_mem_erase hy)) (by rw [hTc]; exact Nat.mod_lt _ hK0)
  have hset1 : PA - PA / (M + 1) ^ p % (M + 1) * (M + 1) ^ p + q * (M + 1) ^ p = arr (M + 1) (Function.update π p q) M := by
    rw [hget p hpM, hPA]; exact arr_set hent hpM
  have hent1 : ∀ t < M, Function.update π p q t < M + 1 := fun t ht => by
    simp only [Function.update_apply]; split_ifs <;> [omega; exact hent t ht]
  have hset2 : arr (M + 1) (Function.update π p q) M - arr (M + 1) (Function.update π p q) M / (M + 1) ^ q % (M + 1) *
      (M + 1) ^ q + p * (M + 1) ^ q = arr (M + 1) (Function.update (Function.update π p q) q p) M := by
    rw [arr_get hent1 hqM]; exact arr_set hent1 hqM
  have hrnd : rnd M (π, r) = (Function.update (Function.update π p q) q p, r / K) := by
    simp only [rnd, step_eq, ← hU, ← hp, hTc, ← hq]
  have hcnt := count_scan_eq hprP hUM
  have hcnt2 := count_scan_eq hprQ (fun y hy => hUM y (Finset.mem_of_mem_erase hy))
  have hrK : r / K ≤ dV M := (Nat.div_le_self _ _).trans hr
  have hrK' : r % K ≤ dV M := (Nat.mod_le _ _).trans hr
  -- the steps
  have s1 := LS.Run.assign (W := Nat.size (dV M)) 9 (ec 0) (σ := dS M (M + 1) PA r K 0 0 i c 0 s 0 0 0 0 x)
    (msz_dS_le (by dvtac))
  simp only [ec_eval, dS_u9] at s1
  have s2 := LS.Run.scanL (P := fixP) (i := 7) (c := 8) (r := 9) (s := 10) (b := 11) (N := 0) (prP PA (M + 1))
    (σ := dS M (M + 1) PA r K 0 0 i c 0 s 0 0 0 0 x) (SP := 12 * M + 60) (W := Nat.size (dV M))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by simp)
    (fun cv sv t => by rw [scSt_dS, exec_fixP, dS_u11])
    (fun cv sv t h1 h2 ht => by
      rw [scSt_dS, dS_u11]; simp only [dS_0] at ht
      exact run_fixP M hPAV hr hKM (by omega) (by omega) (by omega) (by omega) hx (by omega))
    (msz_dS_le (by dvtac)) hW1
  rw [scSt_dS] at s2
  simp only [dS_0, dS_9, hsp, hcnt] at s2
  have s3 := LS.Run.assign (W := Nat.size (dV M)) 5 (ev 10) (σ := dS M (M + 1) PA r K 0 0 M U.card 0 p 0 0 0 0 x)
    (msz_dS_le (by dvtac))
  simp only [ev_eval, dS_10, dS_u5] at s3
  have s4 := LS.Run.assign (W := Nat.size (dV M)) 9 (emod (ev 3) (ev 4))
    (σ := dS M (M + 1) PA r K p 0 M U.card 0 p 0 0 0 0 x) (msz_dS_le (by dvtac))
  simp only [emod_eval, ev_eval, dS_3, dS_4, dS_u9] at s4
  have s5 := LS.Run.assign (W := Nat.size (dV M)) 3 (ediv (ev 3) (ev 4))
    (σ := dS M (M + 1) PA r K p 0 M U.card (r % K) p 0 0 0 0 x) (msz_dS_le (by dvtac))
  simp only [ediv_eval, ev_eval, dS_3, dS_4, dS_u3] at s5
  have s6 := LS.Run.scanL (P := fixQ) (i := 7) (c := 8) (r := 9) (s := 10) (b := 11) (N := 0) (prQ PA (M + 1) p)
    (σ := dS M (M + 1) PA (r / K) K p 0 M U.card (r % K) p 0 0 0 0 x) (SP := 12 * M + 80) (W := Nat.size (dV M))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by simp)
    (fun cv sv t => by rw [scSt_dS, exec_fixQ, dS_u11])
    (fun cv sv t h1 h2 ht => by
      rw [scSt_dS, dS_u11]; simp only [dS_0] at ht
      exact run_fixQ M hPAV hrK hKM (by omega) (by omega) hrK' (by omega) hx (by omega))
    (msz_dS_le (by dvtac)) hW1
  rw [scSt_dS] at s6
  simp only [dS_0, dS_9, hsq, hcnt2] at s6
  have s7 := LS.Run.assign (W := Nat.size (dV M)) 6 (ev 10)
    (σ := dS M (M + 1) PA (r / K) K p 0 M (U.erase p).card (r % K) q 0 0 0 0 x) (msz_dS_le (by dvtac))
  simp only [ev_eval, dS_10, dS_u6] at s7
  have s8 := LS.Run.setL 2 1 5 6 13 (by decide) (by decide) (by decide) (by decide)
    (σ := dS M (M + 1) PA (r / K) K p q M (U.erase p).card (r % K) q 0 0 0 0 x) (W := Nat.size (dV M))
    (by simp) (msz_dS_le (by dvtac)) hW1
    (by simp only [dS_1, dS_5]; exact Nat.size_le_size (pow_le_dV (by omega)))
    (by simp only [dS_2, dS_1, dS_5, dS_6]; exact Nat.size_le_size (set_le_dV hent hpM (by omega)))
  simp only [dS_2, dS_1, dS_5, dS_6, dS_u2, hset1] at s8
  have hPA1 : arr (M + 1) (Function.update π p q) M ≤ dV M := arr_le_dV hent1
  have s9 := LS.Run.setL 2 1 6 5 13 (by decide) (by decide) (by decide) (by decide)
    (σ := dS M (M + 1) (arr (M + 1) (Function.update π p q) M) (r / K) K p q M (U.erase p).card (r % K) q 0 0 0 0 x)
    (W := Nat.size (dV M)) (by simp) (msz_dS_le (by dvtac)) hW1
    (by simp only [dS_1, dS_6]; exact Nat.size_le_size (pow_le_dV (by omega)))
    (by simp only [dS_2, dS_1, dS_5, dS_6]; exact Nat.size_le_size (set_le_dV hent1 hqM (by omega)))
  simp only [dS_2, dS_1, dS_5, dS_6, dS_u2, hset2] at s9
  have hent2 : ∀ t < M, Function.update (Function.update π p q) q p t < M + 1 := fun t ht => by
    simp only [Function.update_apply]; split_ifs <;> [omega; omega; exact hent t ht]
  have hPA2 : arr (M + 1) (Function.update (Function.update π p q) q p) M ≤ dV M := arr_le_dV hent2
  have s10 := LS.Run.assign (W := Nat.size (dV M)) 4 (esub (ev 4) (ec 2))
    (σ := dS M (M + 1) (arr (M + 1) (Function.update (Function.update π p q) q p) M) (r / K) K p q M (U.erase p).card
      (r % K) q 0 0 0 0 x) (msz_dS_le (by dvtac))
  simp only [esub_eval, ev_eval, ec_eval, dS_4, dS_u4] at s10
  have c1 := LS.Run.assign (W := Nat.size (dV M)) 5 (ec 0)
    (σ := dS M (M + 1) (arr (M + 1) (Function.update (Function.update π p q) q p) M) (r / K) (K - 2) p q M
      (U.erase p).card (r % K) q 0 0 0 0 x) (msz_dS_le (by dvtac))
  simp only [ec_eval, dS_u5] at c1
  have c2 := LS.Run.assign (W := Nat.size (dV M)) 6 (ec 0)
    (σ := dS M (M + 1) (arr (M + 1) (Function.update (Function.update π p q) q p) M) (r / K) (K - 2) 0 q M
      (U.erase p).card (r % K) q 0 0 0 0 x) (msz_dS_le (by dvtac))
  simp only [ec_eval, dS_u6] at c2
  have c3 := LS.Run.assign (W := Nat.size (dV M)) 7 (ec 0)
    (σ := dS M (M + 1) (arr (M + 1) (Function.update (Function.update π p q) q p) M) (r / K) (K - 2) 0 0 M
      (U.erase p).card (r % K) q 0 0 0 0 x) (msz_dS_le (by dvtac))
  simp only [ec_eval, dS_u7] at c3
  have c4 := LS.Run.assign (W := Nat.size (dV M)) 8 (ec 0)
    (σ := dS M (M + 1) (arr (M + 1) (Function.update (Function.update π p q) q p) M) (r / K) (K - 2) 0 0 0
      (U.erase p).card (r % K) q 0 0 0 0 x) (msz_dS_le (by dvtac))
  simp only [ec_eval, dS_u8] at c4
  have c5 := LS.Run.assign (W := Nat.size (dV M)) 9 (ec 0)
    (σ := dS M (M + 1) (arr (M + 1) (Function.update (Function.update π p q) q p) M) (r / K) (K - 2) 0 0 0 0
      (r % K) q 0 0 0 0 x) (msz_dS_le (by dvtac))
  simp only [ec_eval, dS_u9] at c5
  have c6 := LS.Run.assign (W := Nat.size (dV M)) 10 (ec 0)
    (σ := dS M (M + 1) (arr (M + 1) (Function.update (Function.update π p q) q p) M) (r / K) (K - 2) 0 0 0 0 0 q
      0 0 0 0 x) (msz_dS_le (by dvtac))
  simp only [ec_eval, dS_u10] at c6
  have hall := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq (c1.seq (c2.seq
    (c3.seq (c4.seq (c5.seq c6))))))))))))))
  refine (hall.congr_out (by rw [hrnd])).mono ?_ le_rfl
  simp only [ec, ev, emod, ediv, esub, RM.LE.steps]
  nlinarith

theorem run_dinit (M r x : ℕ) (hr : r ≤ dV M) (hx : x ≤ dV M) :
    LS.Run dinit (dS M (M + 1) 0 r 0 0 0 0 0 0 0 0 0 0 0 x)
      (dS M (M + 1) (arr (M + 1) id M) r (M - 1) 0 0 0 0 0 0 0 0 0 0 x) (30 * M + 30) (Nat.size (dV M)) := by
  have hW1 := one_le_size_dV M
  have hMV : M + 1 ≤ dV M := le_dV le_rfl
  have hid : ∀ t < M, id t < M + 1 := fun t ht => by simp; omega
  have harr : ∀ j ≤ M, arr (M + 1) id j ≤ dV M := fun j hj =>
    (arr_le (fun t ht => by simp; omega) (by omega)).le.trans (pow_le_dV (by omega))
  have hpw : ∀ j ≤ M + 1, (M + 1) ^ j ≤ dV M := fun j hj => pow_le_dV hj
  have s1 := LS.Run.assign (W := Nat.size (dV M)) 12 (ec 1) (σ := dS M (M + 1) 0 r 0 0 0 0 0 0 0 0 0 0 0 x)
    (msz_dS_le (by dvtac))
  simp only [ec_eval, dS_u12] at s1
  have s2 := LS.Run.rep (n := ev 0) (s := dinitBody) (σ := dS M (M + 1) 0 r 0 0 0 0 0 0 0 0 1 0 0 x) (N := M)
    (S := 24) (W := Nat.size (dV M)) (fun j => dS M (M + 1) (arr (M + 1) id j) r 0 0 0 j 0 0 0 0 ((M + 1) ^ j) 0 0 x)
    (by simp [arr]) (by simp) (fun j hj => by
      have hA := harr j hj.le
      have hA' := harr (j + 1) hj
      have hP := hpw j (by omega)
      have hP' := hpw (j + 1) (by omega)
      have a1 := LS.Run.assign (W := Nat.size (dV M)) 2 (eadd (ev 2) (emul (ev 7) (ev 12)))
        (σ := dS M (M + 1) (arr (M + 1) id j) r 0 0 0 j 0 0 0 0 ((M + 1) ^ j) 0 0 x) (msz_dS_le (by dvtac))
      simp only [eadd_eval, emul_eval, ev_eval, dS_2, dS_7, dS_12, dS_u2] at a1
      rw [show arr (M + 1) id j + j * (M + 1) ^ j = arr (M + 1) id (j + 1) by rw [arr_succ]; rfl] at a1
      have a2 := LS.Run.assign (W := Nat.size (dV M)) 12 (emul (ev 12) (ev 1))
        (σ := dS M (M + 1) (arr (M + 1) id (j + 1)) r 0 0 0 j 0 0 0 0 ((M + 1) ^ j) 0 0 x) (msz_dS_le (by dvtac))
      simp only [emul_eval, ev_eval, dS_12, dS_1, dS_u12, ← pow_succ] at a2
      have a3 := LS.Run.assign (W := Nat.size (dV M)) 7 (eadd (ev 7) (ec 1))
        (σ := dS M (M + 1) (arr (M + 1) id (j + 1)) r 0 0 0 j 0 0 0 0 ((M + 1) ^ (j + 1)) 0 0 x) (msz_dS_le (by dvtac))
      simp only [eadd_eval, ev_eval, ec_eval, dS_7, dS_u7] at a3
      refine (a1.seq (a2.seq a3)).mono ?_ le_rfl
      simp [eadd, emul, ev, ec, RM.LE.steps])
    (msz_dS_le (by dvtac))
  have s3 := LS.Run.assign (W := Nat.size (dV M)) 12 (ec 0)
    (σ := dS M (M + 1) (arr (M + 1) id M) r 0 0 0 M 0 0 0 0 ((M + 1) ^ M) 0 0 x)
    (msz_dS_le (by have := harr M le_rfl; have := hpw M (by omega); dvtac))
  simp only [ec_eval, dS_u12] at s3
  have s4 := LS.Run.assign (W := Nat.size (dV M)) 7 (ec 0)
    (σ := dS M (M + 1) (arr (M + 1) id M) r 0 0 0 M 0 0 0 0 0 0 0 x)
    (msz_dS_le (by have := harr M le_rfl; dvtac))
  simp only [ec_eval, dS_u7] at s4
  have s5 := LS.Run.assign (W := Nat.size (dV M)) 4 (esub (ev 0) (ec 1))
    (σ := dS M (M + 1) (arr (M + 1) id M) r 0 0 0 0 0 0 0 0 0 0 0 x)
    (msz_dS_le (by have := harr M le_rfl; dvtac))
  simp only [esub_eval, ev_eval, ec_eval, dS_0, dS_u4] at s5
  refine (s1.seq (s2.seq (s3.seq (s4.seq s5)))).mono ?_ le_rfl
  simp only [ec, ev, esub, RM.LE.steps]
  omega

theorem rnd_snd_le (M : ℕ) : ∀ (k : ℕ) (π : ℕ → ℕ) (r : ℕ), ((rnd M)^[k] (π, r)).2 ≤ r
  | 0, _, _ => le_rfl
  | k + 1, π, r => by
    rw [Function.iterate_succ_apply]
    exact (rnd_snd_le M k _ _).trans (Nat.div_le_self _ _)

/-- **Decoding, as a run.** -/
theorem run_decodeL (M r x : ℕ) (hM : Even M) (hr : r < npair M) (hx : x ≤ dV M) :
    LS.Run decodeL (dS M (M + 1) 0 r 0 0 0 0 0 0 0 0 0 0 0 x)
      (dS M (M + 1) (arr (M + 1) (dec (M / 2) id (Finset.range M) r) M) 0 0 0 0 0 0 0 0 0 0 0 0 x)
      (500 * (M + 1) ^ 3) (Nat.size (dV M)) := by
  have hW1 := one_le_size_dV M
  have hMV : M + 1 ≤ dV M := le_dV le_rfl
  have hrV : r ≤ dV M := hr.le.trans ((npair_le M).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have s1 := run_dinit M r x hrV hx
  set f : ℕ → Fin 16 → ℕ := fun k => dS M (M + 1) (arr (M + 1) ((rnd M)^[k] (id, r)).1 M) ((rnd M)^[k] (id, r)).2
    (M - 1 - 2 * k) 0 0 0 0 0 0 0 0 0 0 x with hf
  have s2 := LS.Run.rep (n := ediv (ev 0) (ec 2)) (s := dround)
    (σ := dS M (M + 1) (arr (M + 1) id M) r (M - 1) 0 0 0 0 0 0 0 0 0 0 x) (N := M / 2)
    (S := 400 * (M + 1) * (M + 1)) (W := Nat.size (dV M)) f (by simp [hf]) (by simp) (fun k hk => by
      obtain ⟨hb, hc⟩ := below_iter_rnd (M := M) k id r (by rw [unp_id, Finset.card_range]; omega)
        (fun t ht => ht)
      rw [unp_id, Finset.card_range] at hc
      have h2 : 2 ≤ (unp M ((rnd M)^[k] (id, r)).1).card := by rw [hc]; omega
      have e := run_dround M _ ((rnd M)^[k] (id, r)).2 h2 hb x 0 0 0 ((rnd_snd_le M k id r).trans hrV) hx
        (by omega) (by omega) (by omega)
      rw [hc] at e
      simp only [hf]
      rw [show M - 1 - 2 * k = M - 2 * k - 1 by omega, show M - 1 - 2 * (k + 1) = M - 2 * k - 1 - 2 by omega,
        Function.iterate_succ_apply']
      exact e)
    (msz_dS_le (by have := arr_le_dV (M := M) (f := id) (fun t ht => by simp; omega); dvtac))
  have hfin : f (M / 2) = dS M (M + 1) (arr (M + 1) (dec (M / 2) id (Finset.range M) r) M)
      ((rnd M)^[M / 2] (id, r)).2 0 0 0 0 0 0 0 0 0 0 0 x := by
    simp only [hf]
    rw [← unp_id, iter_rnd (M / 2) id r (by rw [unp_id, Finset.card_range]; obtain ⟨j, hj⟩ := hM; omega)]
    congr 1; omega
  rw [hfin] at s2
  have hent : ∀ t < M, dec (M / 2) id (Finset.range M) r t < M + 1 := by
    obtain ⟨hb, -⟩ := below_iter_rnd (M := M) (M / 2) id r (by rw [unp_id, Finset.card_range]; omega) (fun t ht => ht)
    rw [← unp_id, iter_rnd (M / 2) id r (by rw [unp_id, Finset.card_range]; obtain ⟨j, hj⟩ := hM; omega)]
    intro t ht; have := hb t ht; omega
  have hPA := arr_le_dV hent
  have hR := (rnd_snd_le M (M / 2) id r).trans hrV
  have s3 := LS.Run.assign (W := Nat.size (dV M)) 4 (ec 0)
    (σ := dS M (M + 1) (arr (M + 1) (dec (M / 2) id (Finset.range M) r) M) ((rnd M)^[M / 2] (id, r)).2 0 0 0 0 0 0 0 0 0
      0 0 x) (msz_dS_le (by dvtac))
  simp only [ec_eval, dS_u4] at s3
  have s4 := LS.Run.assign (W := Nat.size (dV M)) 3 (ec 0)
    (σ := dS M (M + 1) (arr (M + 1) (dec (M / 2) id (Finset.range M) r) M) ((rnd M)^[M / 2] (id, r)).2 0 0 0 0 0 0 0 0 0
      0 0 x) (msz_dS_le (by dvtac))
  simp only [ec_eval, dS_u3] at s4
  refine (s1.seq (s2.seq (s3.seq s4))).mono ?_ le_rfl
  simp only [ec, ev, ediv, RM.LE.steps, RM.LE.eval, BOp.f]
  have : M / 2 * (400 * (M + 1) * (M + 1) + 6) ≤ 400 * (M + 1) ^ 3 + 6 * (M + 1) := by
    have : M / 2 ≤ M + 1 := by omega
    calc M / 2 * (400 * (M + 1) * (M + 1) + 6) ≤ (M + 1) * (400 * (M + 1) * (M + 1) + 6) := Nat.mul_le_mul_right _ this
      _ = 400 * (M + 1) ^ 3 + 6 * (M + 1) := by ring
  have hP : M + 1 ≤ (M + 1) ^ 3 := Nat.le_self_pow (by omega) _
  generalize M / 2 * (400 * (M + 1) * (M + 1) + 6) = X at this ⊢
  generalize (M + 1) ^ 3 = P at this hP ⊢
  omega

end

end FullParams

end RegularSampling
