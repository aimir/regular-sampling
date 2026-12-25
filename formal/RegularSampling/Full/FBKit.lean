/-
  M5, switching samplers: a deterministic LOOP toolkit.

  * `LS.writes`: the registers a program may assign; the others keep their values (`exec_of_writes`).
  * `scanL`: a scan over `t < N` with a predicate sub-program; it counts the `t` satisfying the predicate and selects
    the `r`-th one (`Nat.count`, `Nat.nth`; `exec_scanL`).
  * Packed arrays: `arr B f L = Σ_{t < L} f t · Bᵗ` with entries below `B`; reading (`getL`) and writing (`setL`).
-/
import RegularSampling.Full.ClsProg
import RegularSampling.Machine.RM.BitBound

namespace RegularSampling

namespace RM

namespace LS

variable {a : ℕ}

/-! ### Written registers -/

/-- Whether a program may assign register `j`. -/
def writes (j : Fin a) : LS a → Bool
  | .skip => false
  | .assign i _ => decide (i = j)
  | .seq s t => s.writes j || t.writes j
  | .ite _ s t => s.writes j || t.writes j
  | .rep _ s => s.writes j

theorem exec_of_writes (j : Fin a) : ∀ (s : LS a) (σ : Fin a → ℕ), s.writes j = false → s.exec σ j = σ j
  | .skip, _, _ => rfl
  | .assign i e, σ, h => by
    simp only [LS.writes, decide_eq_false_iff_not] at h
    simp [LS.exec, Function.update_of_ne (Ne.symm h)]
  | .seq s t, σ, h => by
    simp only [LS.writes, Bool.or_eq_false_iff] at h
    simp only [LS.exec]
    rw [exec_of_writes j t _ h.2, exec_of_writes j s _ h.1]
  | .ite c s t, σ, h => by
    simp only [LS.writes, Bool.or_eq_false_iff] at h
    simp only [LS.exec]
    split_ifs
    · exact exec_of_writes j s _ h.1
    · exact exec_of_writes j t _ h.2
  | .rep n s, σ, h => by
    simp only [LS.writes] at h
    simp only [LS.exec]
    induction (n.eval σ) with
    | zero => rfl
    | succ N ih => rw [Function.iterate_succ_apply', exec_of_writes j s _ h, ih]

/-- **Reached states**: every state at which an expression is evaluated has registers of at most `W` bits. -/
def Reach (W : ℕ) : LS a → (Fin a → ℕ) → Prop
  | .skip, _ => True
  | .assign _ _, σ => msz σ ≤ W
  | .seq s t, σ => s.Reach W σ ∧ t.Reach W (s.exec σ)
  | .ite c s t, σ => msz σ ≤ W ∧ (if c.eval σ ≠ 0 then s.Reach W σ else t.Reach W σ)
  | .rep n s, σ => msz σ ≤ W ∧ ∀ j < n.eval σ, s.Reach W ((s.exec)^[j] σ)

/-- The largest expression (in nodes). -/
def nnm : LS a → ℕ
  | .skip => 0
  | .assign _ e => e.nn
  | .seq s t => max s.nnm t.nnm
  | .ite c s t => max c.nn (max s.nnm t.nnm)
  | .rep n s => max n.nn s.nnm

theorem mb_le_e {e : RM.LE a} {σ : Fin a → ℕ} {W C : ℕ} (hc : e.mc ≤ C) (h : msz σ ≤ W) :
    e.mb σ ≤ e.nn * (W + C + 1) :=
  (LE.mb_le_bm (fun i => (size_le_msz σ i).trans h) e).trans (LE.bm_le_nn W C e hc)

/-- **Bits from reached states**: if the reached states have registers of at most `W` bits and the constants at most
`C` bits, every value computed has at most `nnm · (W + C + 1)` bits. -/
theorem mb_le_reach (C W : ℕ) : ∀ (s : LS a) (σ : Fin a → ℕ), s.mc ≤ C → s.Reach W σ → s.mb σ ≤ s.nnm * (W + C + 1)
  | .skip, _, _, _ => by simp [LS.mb]
  | .assign _ e, σ, hc, h => mb_le_e hc h
  | .seq s t, σ, hc, h => by
    simp only [LS.mc, max_le_iff] at hc
    simp only [LS.mb, nnm]
    refine max_le ((mb_le_reach C W s σ hc.1 h.1).trans ?_) ((mb_le_reach C W t _ hc.2 h.2).trans ?_) <;>
      exact Nat.mul_le_mul_right _ (by omega)
  | .ite c s t, σ, hc, h => by
    simp only [LS.mc, max_le_iff] at hc
    simp only [LS.mb, nnm]
    refine max_le ((mb_le_e hc.1 h.1).trans (Nat.mul_le_mul_right _ (by omega))) ?_
    have h2 := h.2
    split_ifs at h2 ⊢
    · exact (mb_le_reach C W s σ hc.2.1 h2).trans (Nat.mul_le_mul_right _ (by omega))
    · exact (mb_le_reach C W t σ hc.2.2 h2).trans (Nat.mul_le_mul_right _ (by omega))
  | .rep n s, σ, hc, h => by
    simp only [LS.mc, max_le_iff] at hc
    simp only [LS.mb, nnm]
    refine max_le ((mb_le_e hc.1 h.1).trans (Nat.mul_le_mul_right _ (by omega))) (Finset.sup_le fun j hj => ?_)
    exact (mb_le_reach C W s _ hc.2 (h.2 j (Finset.mem_range.1 hj))).trans (Nat.mul_le_mul_right _ (by omega))

theorem size_eval_le_max (σ : Fin a → ℕ) : ∀ e : RM.LE a, Nat.size (e.eval σ) ≤ max (msz σ) (e.mb σ)
  | .var i => le_max_of_le_left (size_le_msz σ i)
  | .const c => le_max_of_le_right le_rfl
  | .bin o x y => le_max_of_le_right (by simp only [LE.mb]; exact le_max_right _ _)

/-- The registers after a program: the initial ones or values it computed. -/
theorem msz_exec_le : ∀ (s : LS a) (σ : Fin a → ℕ), msz (s.exec σ) ≤ max (msz σ) (s.mb σ)
  | .skip, σ => le_max_left _ _
  | .assign i e, σ => (msz_update_le σ i _).trans (max_le (le_max_left _ _) (size_eval_le_max σ e))
  | .seq s t, σ => by
    simp only [LS.exec, LS.mb]
    have h1 := msz_exec_le s σ
    have h2 := msz_exec_le t (s.exec σ)
    omega
  | .ite c s t, σ => by
    simp only [LS.exec, LS.mb]
    split_ifs
    · have := msz_exec_le s σ; omega
    · have := msz_exec_le t σ; omega
  | .rep n s, σ => by
    simp only [LS.exec, LS.mb]
    have key : ∀ j ≤ n.eval σ, msz ((s.exec)^[j] σ) ≤
        max (msz σ) ((Finset.range (n.eval σ)).sup fun i => s.mb ((s.exec)^[i] σ)) := by
      intro j hj
      induction j with
      | zero => exact le_max_left _ _
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        have h1 := msz_exec_le s ((s.exec)^[j] σ)
        have h2 : s.mb ((s.exec)^[j] σ) ≤ (Finset.range (n.eval σ)).sup fun i => s.mb ((s.exec)^[i] σ) :=
          Finset.le_sup (f := fun i => s.mb ((s.exec)^[i] σ)) (Finset.mem_range.2 (by omega))
        have := ih (by omega)
        omega
    have := key _ le_rfl
    omega

/-- **Reached states from bits**: a program computing values of at most `B` bits from registers of at most `B` bits
only reaches states with registers of at most `B` bits. -/
theorem reach_of_mb {B : ℕ} : ∀ (s : LS a) (σ : Fin a → ℕ), s.mb σ ≤ B → msz σ ≤ B → s.Reach B σ
  | .skip, _, _, _ => trivial
  | .assign _ _, _, _, h => h
  | .seq s t, σ, hb, h => by
    simp only [LS.mb, max_le_iff] at hb
    exact ⟨reach_of_mb s σ hb.1 h, reach_of_mb t _ hb.2 ((msz_exec_le s σ).trans (max_le h hb.1))⟩
  | .ite c s t, σ, hb, h => by
    simp only [LS.mb, max_le_iff] at hb
    refine ⟨h, ?_⟩
    have h2 := hb.2
    split_ifs at h2 ⊢
    · exact reach_of_mb s σ h2 h
    · exact reach_of_mb t σ h2 h
  | .rep n s, σ, hb, h => by
    simp only [LS.mb, max_le_iff, Finset.sup_le_iff, Finset.mem_range] at hb
    refine ⟨h, fun j hj => reach_of_mb s _ (hb.2 j hj) ?_⟩
    have key : ∀ i ≤ j, msz ((s.exec)^[i] σ) ≤ B := by
      intro i hi
      induction i with
      | zero => exact h
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact (msz_exec_le s _).trans (max_le (ih (by omega)) (hb.2 i (by omega)))
    exact key j le_rfl

theorem Reach.mono {W W' : ℕ} (hW : W ≤ W') : ∀ (s : LS a) (σ : Fin a → ℕ), s.Reach W σ → s.Reach W' σ
  | .skip, _, _ => trivial
  | .assign _ _, _, h => h.trans hW
  | .seq s t, σ, h => ⟨Reach.mono hW s σ h.1, Reach.mono hW t _ h.2⟩
  | .ite c s t, σ, h => by
    refine ⟨h.1.trans hW, ?_⟩
    have h2 := h.2
    split_ifs at h2 ⊢
    · exact Reach.mono hW s σ h2
    · exact Reach.mono hW t σ h2
  | .rep n s, σ, h => ⟨h.1.trans hW, fun j hj => Reach.mono hW s _ (h.2 j hj)⟩

end LS

end RM

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

section Kit

variable {a : ℕ}

/-! ### More expressions -/

/-- `[x = y]`. -/
def eeq (x y : RM.LE a) : RM.LE a := eeqz (eadd (esub x y) (esub y x))
/-- `[x ≠ y]`. -/
def ene (x y : RM.LE a) : RM.LE a := epos (eadd (esub x y) (esub y x))

@[simp] theorem eeq_eval (σ : Fin a → ℕ) (x y : RM.LE a) : (eeq x y).eval σ = (decide (x.eval σ = y.eval σ)).toNat := by
  simp only [eeq, eeqz_eval, eadd_eval, esub_eval]
  congr 2; apply propext; omega

@[simp] theorem ene_eval (σ : Fin a → ℕ) (x y : RM.LE a) : (ene x y).eval σ = (decide (x.eval σ ≠ y.eval σ)).toNat := by
  simp only [ene, epos_eval, eadd_eval, esub_eval]
  congr 2; apply propext; omega

/-! ### Scans -/

/-- The body of a scan: run the predicate (into `b`), then count and select, then clear `b` and advance `i`. -/
def scanBody (P : LS a) (i c r s b : Fin a) : LS a :=
  .seq P (.seq (.ite (ev b) (.seq (.ite (eeq (ev c) (ev r)) (.assign s (ev i)) .skip) (.assign c (eadd (ev c) (ec 1))))
    .skip) (.seq (.assign b (ec 0)) (.assign i (eadd (ev i) (ec 1)))))

/-- **A scan** over `t < N` (register `N`): with `pr t` in `b` after `P` (at `i = t`), it leaves the number of
`t < N` with `pr t` in `c` and the `r`-th such `t` (register `r`; `0` if there are not that many) in `s`. -/
def scanL (P : LS a) (i c r s b N : Fin a) : LS a :=
  .seq (.assign c (ec 0)) (.seq (.assign s (ec 0)) (.seq (.assign i (ec 0)) (.rep (ev N) (scanBody P i c r s b))))

/-- The scan's states: the counter, the selection and the index updated. -/
def scSt (σ : Fin a → ℕ) (i c s : Fin a) (cv sv iv : ℕ) : Fin a → ℕ :=
  Function.update (Function.update (Function.update σ c cv) s sv) i iv

/-- The selection after scanning `t < T`. -/
def scSel (pr : ℕ → Bool) (r T : ℕ) : ℕ := if r < Nat.count (fun t => pr t = true) T then Nat.nth (fun t => pr t = true) r else 0

theorem scSel_succ (pr : ℕ → Bool) (r T : ℕ) :
    scSel pr r (T + 1) = if pr T = true ∧ Nat.count (fun t => pr t = true) T = r then T else scSel pr r T := by
  unfold scSel
  rw [Nat.count_succ]
  by_cases hp : pr T = true
  · by_cases hc : Nat.count (fun t => pr t = true) T = r
    · have h1 : r < Nat.count (fun t => pr t = true) T + 1 := by omega
      simp only [hp, h1, and_self, hc, ite_true]
      rw [← hc, Nat.nth_count hp]; simp
    · have h1 : (r < Nat.count (fun t => pr t = true) T + 1) ↔ r < Nat.count (fun t => pr t = true) T := by omega
      simp [hp, h1, hc]
  · simp [hp]

theorem scSel_le (pr : ℕ → Bool) (r T : ℕ) : scSel pr r T ≤ T := by
  unfold scSel; split_ifs with h
  · exact (Nat.nth_lt_of_lt_count h).le
  · exact Nat.zero_le _

variable {P : LS a} {i c r s b N : Fin a}

theorem exec_scanBody (pr : ℕ → Bool) (σ : Fin a → ℕ)
    (hci : c ≠ i) (hsi : s ≠ i) (hcs : c ≠ s) (hbi : b ≠ i) (hbc : b ≠ c) (hbs : b ≠ s) (hri : r ≠ i) (hrc : r ≠ c)
    (hrs : r ≠ s) (hrb : r ≠ b) (hb0 : σ b = 0)
    (hP : ∀ cv sv t, cv ≤ t → sv ≤ t → t < σ N → P.exec (scSt σ i c s cv sv t) = Function.update (scSt σ i c s cv sv t) b (pr t).toNat)
    (T : ℕ) (hT : T < σ N) :
    (scanBody P i c r s b).exec (scSt σ i c s (Nat.count (fun t => pr t = true) T) (scSel pr (σ r) T) T) =
      scSt σ i c s (Nat.count (fun t => pr t = true) (T + 1)) (scSel pr (σ r) (T + 1)) (T + 1) := by
  have hr : ∀ cv sv t, scSt σ i c s cv sv t r = σ r := fun cv sv t => by
    simp [scSt, Function.update_of_ne hri, Function.update_of_ne hrs, Function.update_of_ne hrc]
  have hb : ∀ cv sv t, scSt σ i c s cv sv t b = 0 := fun cv sv t => by
    simp [scSt, Function.update_of_ne hbi, Function.update_of_ne hbs, Function.update_of_ne hbc, hb0]
  have hPT := hP (Nat.count (fun t => pr t = true) T) (scSel pr (σ r) T) T (Nat.count_le _) (scSel_le pr (σ r) T) hT
  simp only [scanBody, LS.exec, hPT]
  rw [scSel_succ, Nat.count_succ]
  funext j
  have := hci.symm; have := hsi.symm; have := hcs.symm; have := hbi.symm; have := hbc.symm; have := hbs.symm
  have := hri.symm; have := hrc.symm; have := hrs.symm; have := hrb.symm
  by_cases hp : pr T = true
  · by_cases hcr : Nat.count (fun t => pr t = true) T = σ r
    · simp [scSt, Function.update_apply, hp, hcr, hr, hb0, *]
      split_ifs <;> simp_all
    · simp [scSt, Function.update_apply, hp, hcr, hr, hb0, *]
      split_ifs <;> simp_all
  · simp [scSt, Function.update_apply, hp, hr, hb0, *]
    split_ifs <;> simp_all

theorem scSel_zero (pr : ℕ → Bool) (r : ℕ) : scSel pr r 0 = 0 := by simp [scSel]

theorem iter_scanBody (pr : ℕ → Bool) (σ : Fin a → ℕ)
    (hci : c ≠ i) (hsi : s ≠ i) (hcs : c ≠ s) (hbi : b ≠ i) (hbc : b ≠ c) (hbs : b ≠ s) (hri : r ≠ i) (hrc : r ≠ c)
    (hrs : r ≠ s) (hrb : r ≠ b) (hb0 : σ b = 0)
    (hP : ∀ cv sv t, cv ≤ t → sv ≤ t → t < σ N → P.exec (scSt σ i c s cv sv t) = Function.update (scSt σ i c s cv sv t) b (pr t).toNat)
    (T : ℕ) (hT : T ≤ σ N) : ((scanBody P i c r s b).exec)^[T] (scSt σ i c s 0 0 0) =
      scSt σ i c s (Nat.count (fun t => pr t = true) T) (scSel pr (σ r) T) T := by
  induction T with
  | zero => simp [scSel_zero]
  | succ T ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    exact exec_scanBody pr σ hci hsi hcs hbi hbc hbs hri hrc hrs hrb hb0 hP T (by omega)

/-- **The scan's result.** -/
theorem exec_scanL (pr : ℕ → Bool) (σ : Fin a → ℕ)
    (hci : c ≠ i) (hsi : s ≠ i) (hcs : c ≠ s) (hbi : b ≠ i) (hbc : b ≠ c) (hbs : b ≠ s) (hri : r ≠ i) (hrc : r ≠ c)
    (hrs : r ≠ s) (hrb : r ≠ b) (hNi : N ≠ i) (hNc : N ≠ c) (hNs : N ≠ s) (hb0 : σ b = 0)
    (hP : ∀ cv sv t, cv ≤ t → sv ≤ t → t < σ N → P.exec (scSt σ i c s cv sv t) = Function.update (scSt σ i c s cv sv t) b (pr t).toNat) :
    (scanL P i c r s b N).exec σ =
      scSt σ i c s (Nat.count (fun t => pr t = true) (σ N)) (scSel pr (σ r) (σ N)) (σ N) := by
  have h0 : Function.update (Function.update (Function.update σ c 0) s 0) i 0 =
      scSt σ i c s (Nat.count (fun t => pr t = true) 0) (scSel pr (σ r) 0) 0 := by
    rw [Nat.count_zero, scSel_zero]; rfl
  have hN : (ev N : RM.LE a).eval (scSt σ i c s 0 0 0) = σ N := by
    simp [scSt, Function.update_of_ne hNi, Function.update_of_ne hNs, Function.update_of_ne hNc]
  simp only [scanL, LS.exec, ec_eval]
  rw [h0, Nat.count_zero, scSel_zero, hN]
  exact iter_scanBody pr σ hci hsi hcs hbi hbc hbs hri hrc hrs hrb hb0 hP _ le_rfl

/-! ### Runs: result, operation count and reached states together -/

/-- `s` runs from `σ` to `σ'` in at most `S` operations, through states of registers of at most `W` bits. -/
structure LS.Run (s : LS a) (σ σ' : Fin a → ℕ) (S W : ℕ) : Prop where
  exec : s.exec σ = σ'
  steps : s.steps σ ≤ S
  reach : s.Reach W σ

namespace LS.Run

theorem seq {s₁ s₂ : LS a} {σ σ₁ σ₂ : Fin a → ℕ} {S₁ S₂ W : ℕ} (h₁ : LS.Run s₁ σ σ₁ S₁ W)
    (h₂ : LS.Run s₂ σ₁ σ₂ S₂ W) : LS.Run (.seq s₁ s₂) σ σ₂ (S₁ + S₂) W :=
  ⟨by simp only [LS.exec, h₁.exec, h₂.exec], by simp only [LS.steps, h₁.exec]; exact Nat.add_le_add h₁.steps h₂.steps,
    ⟨h₁.reach, by rw [h₁.exec]; exact h₂.reach⟩⟩

theorem mono {s : LS a} {σ σ' : Fin a → ℕ} {S S' W W' : ℕ} (h : LS.Run s σ σ' S W) (hS : S ≤ S') (hW : W ≤ W') :
    LS.Run s σ σ' S' W' := ⟨h.exec, h.steps.trans hS, LS.Reach.mono hW s σ h.reach⟩

theorem of_mb {s : LS a} {σ σ' : Fin a → ℕ} {S B : ℕ} (he : s.exec σ = σ') (hs : s.steps σ ≤ S) (hb : s.mb σ ≤ B)
    (hσ : msz σ ≤ B) : LS.Run s σ σ' S B := ⟨he, hs, LS.reach_of_mb s σ hb hσ⟩

theorem congr_out {s : LS a} {σ σ' σ'' : Fin a → ℕ} {S W : ℕ} (h : LS.Run s σ σ' S W) (e : σ' = σ'') :
    LS.Run s σ σ'' S W := e ▸ h

theorem assign (i : Fin a) (e : RM.LE a) {σ : Fin a → ℕ} {W : ℕ} (h : msz σ ≤ W) :
    LS.Run (.assign i e) σ (Function.update σ i (e.eval σ)) (e.steps + 2) W := ⟨rfl, le_rfl, h⟩

theorem skip {σ : Fin a → ℕ} {W : ℕ} : LS.Run (.skip : LS a) σ σ 1 W := ⟨rfl, le_rfl, trivial⟩

theorem ite_pos {c : RM.LE a} {s t : LS a} {σ σ' : Fin a → ℕ} {S W : ℕ} (hc : c.eval σ ≠ 0) (h : LS.Run s σ σ' S W)
    (hW : msz σ ≤ W) : LS.Run (.ite c s t) σ σ' (c.steps + 4 + S) W :=
  ⟨by simp [LS.exec, hc, h.exec], by have := h.steps; simp only [LS.steps, if_pos hc]; omega,
    ⟨hW, by simp only [if_pos hc]; exact h.reach⟩⟩

theorem ite_neg {c : RM.LE a} {s t : LS a} {σ σ' : Fin a → ℕ} {S W : ℕ} (hc : c.eval σ = 0) (h : LS.Run t σ σ' S W)
    (hW : msz σ ≤ W) : LS.Run (.ite c s t) σ σ' (c.steps + 4 + S) W :=
  ⟨by simp [LS.exec, hc, h.exec], by
    have := h.steps; simp only [LS.steps, hc, ne_eq, not_true_eq_false, if_false]; omega,
    ⟨hW, by simp only [hc, ne_eq, not_true_eq_false, if_false]; exact h.reach⟩⟩

/-- A counted loop through given states. -/
theorem rep {n : RM.LE a} {s : LS a} {σ : Fin a → ℕ} {N S W : ℕ} (f : ℕ → Fin a → ℕ) (h0 : f 0 = σ)
    (hN : n.eval σ = N) (h : ∀ j < N, LS.Run s (f j) (f (j + 1)) S W) (hW : msz σ ≤ W) :
    LS.Run (.rep n s) σ (f N) (n.steps + 2 + N * (S + 6)) W := by
  have hit : ∀ j ≤ N, (s.exec)^[j] σ = f j := by
    intro j hj
    induction j with
    | zero => simp [h0]
    | succ j ih => rw [Function.iterate_succ_apply', ih (by omega), (h j (by omega)).exec]
  refine ⟨by simp only [LS.exec, hN]; exact hit N le_rfl, ?_, ⟨hW, fun j hj => ?_⟩⟩
  · have := LSK.steps_rep_le n s σ S (fun j hj => by rw [hit j (by omega)]; exact (h j (by omega)).steps)
    rwa [hN] at this
  · rw [hN] at hj; rw [hit j hj.le]; exact (h j hj).reach

end LS.Run

/-! ### Renamed runs -/

theorem LS.reach_rename {b : ℕ} {f : Fin a → Fin b} (hf : Function.Injective f) {W : ℕ} :
    ∀ (s : LS a) (τ : Fin b → ℕ), s.Reach W (τ ∘ f) → mszOut f τ ≤ W → (s.rename f).Reach W τ
  | .skip, _, _, _ => trivial
  | .assign _ _, τ, h, ho => (msz_le_out hf τ).trans (max_le h ho)
  | .seq s t, τ, h, ho => by
    refine ⟨LS.reach_rename hf s τ h.1 ho, ?_⟩
    rw [LS.exec_rename hf]
    refine LS.reach_rename hf t _ ?_ ?_
    · rw [merge_comp hf]; exact h.2
    · rw [mszOut_merge]; exact ho
  | .ite c s t, τ, h, ho => by
    refine ⟨(msz_le_out hf τ).trans (max_le h.1 ho), ?_⟩
    have h2 := h.2
    simp only [LE.eval_rename]
    split_ifs at h2 ⊢
    · exact LS.reach_rename hf s τ h2 ho
    · exact LS.reach_rename hf t τ h2 ho
  | .rep n s, τ, h, ho => by
    refine ⟨(msz_le_out hf τ).trans (max_le h.1 ho), fun j hj => ?_⟩
    rw [LE.eval_rename] at hj
    rw [LS.exec_rename' hf s (LS.exec_rename hf s)]
    refine LS.reach_rename hf s _ ?_ ?_
    · rw [merge_comp hf]; exact h.2 j hj
    · rw [mszOut_merge]; exact ho

/-- **A renamed run.** -/
theorem LS.Run.rename {b : ℕ} {f : Fin a → Fin b} (hf : Function.Injective f) {s : LS a} {τ : Fin b → ℕ}
    {σ' : Fin a → ℕ} {S W : ℕ} (h : LS.Run s (τ ∘ f) σ' S W) (ho : mszOut f τ ≤ W) :
    LS.Run (s.rename f) τ (merge f τ σ') S W :=
  ⟨by rw [LS.exec_rename hf, h.exec], by rw [LS.steps_rename hf]; exact h.steps, LS.reach_rename hf s τ h.reach ho⟩

/-! ### Packed arrays -/

/-- A packed array: entries `f t` (`t < L`) in base `B`. -/
def arr (B : ℕ) (f : ℕ → ℕ) (L : ℕ) : ℕ := ∑ t ∈ Finset.range L, f t * B ^ t

theorem arr_succ (B : ℕ) (f : ℕ → ℕ) (L : ℕ) : arr B f (L + 1) = arr B f L + f L * B ^ L := by
  simp [arr, Finset.sum_range_succ]

theorem arr_split (B : ℕ) (f : ℕ → ℕ) {t L : ℕ} (ht : t < L) :
    arr B f L = arr B f t + B ^ t * (f t + B * arr B (fun x => f (t + 1 + x)) (L - (t + 1))) := by
  unfold arr
  obtain ⟨m, rfl⟩ : ∃ m, L = t + 1 + m := ⟨L - (t + 1), by omega⟩
  have h2 : ∑ x ∈ Finset.range m, f (t + 1 + x) * B ^ (t + 1 + x) =
      B ^ t * (B * ∑ x ∈ Finset.range m, f (t + 1 + x) * B ^ x) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [Finset.sum_range_add, Finset.sum_range_succ, show t + 1 + m - (t + 1) = m by omega, h2]; ring

theorem arr_lt {B : ℕ} {f : ℕ → ℕ} {L : ℕ} (hf : ∀ t < L, f t < B) : arr B f L < B ^ L ∨ L = 0 := by
  induction L with
  | zero => right; rfl
  | succ L ih =>
    left
    have ih' : arr B f L < B ^ L ∨ L = 0 := ih (fun t ht => hf t (by omega))
    have h1 := hf L (by omega)
    have hB : 1 ≤ B := by omega
    unfold arr at ih' ⊢
    rw [Finset.sum_range_succ, pow_succ]
    rcases ih' with h | h
    · have : f L * B ^ L ≤ (B - 1) * B ^ L := Nat.mul_le_mul_right _ (by omega)
      have h2 : (B - 1) * B ^ L + B ^ L = B ^ L * B := by
        rw [Nat.sub_mul, one_mul, mul_comm]; have : B ^ L ≤ B ^ L * B := Nat.le_mul_of_pos_right _ hB; omega
      omega
    · subst h; simp; omega

theorem arr_lt_pow {B : ℕ} {f : ℕ → ℕ} {L : ℕ} (hf : ∀ t < L, f t < B) (hB : 1 ≤ B) : arr B f L < B ^ L ∨ L = 0 :=
  arr_lt hf

theorem arr_le {B : ℕ} {f : ℕ → ℕ} {L : ℕ} (hf : ∀ t < L, f t < B) (hB : 1 ≤ B) : arr B f L < B ^ L := by
  rcases arr_lt hf with h | h
  · exact h
  · subst h; simp [arr]

/-- Reading an entry. -/
theorem arr_get {B : ℕ} {f : ℕ → ℕ} {L t : ℕ} (hf : ∀ t < L, f t < B) (ht : t < L) :
    arr B f L / B ^ t % B = f t := by
  have hB : 1 ≤ B := by have := hf t ht; omega
  rw [arr_split B f ht]
  have hlow := arr_le (L := t) (fun x hx => hf x (by omega)) hB
  rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlow, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hf t ht)]

/-- Writing an entry. -/
theorem arr_set {B : ℕ} {f : ℕ → ℕ} {L t v : ℕ} (hf : ∀ t < L, f t < B) (ht : t < L) :
    arr B f L - f t * B ^ t + v * B ^ t = arr B (Function.update f t v) L := by
  rw [arr_split B f ht, arr_split B (Function.update f t v) ht]
  have hlow : arr B (Function.update f t v) t = arr B f t :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (by simp at hx; omega)]
  have hhigh : arr B (fun x => Function.update f t v (t + 1 + x)) (L - (t + 1)) =
      arr B (fun x => f (t + 1 + x)) (L - (t + 1)) :=
    Finset.sum_congr rfl fun x _ => by simp only; rw [Function.update_of_ne (by omega)]
  rw [hlow, hhigh, Function.update_self]
  have e1 : arr B f t + B ^ t * (f t + B * arr B (fun x => f (t + 1 + x)) (L - (t + 1))) =
      (arr B f t + B ^ t * (B * arr B (fun x => f (t + 1 + x)) (L - (t + 1)))) + f t * B ^ t := by ring
  rw [e1, Nat.add_sub_cancel]; ring

/-! ### Reading and writing programs -/

/-- `pw := Bᵗ` (by a counted loop). -/
def powL (pw B t : Fin a) : LS a := .seq (.assign pw (ec 1)) (.rep (ev t) (.assign pw (emul (ev pw) (ev B))))

theorem iter_powBody (pw B : Fin a) (hB : pw ≠ B) (σ : Fin a → ℕ) (k : ℕ) :
    ((LS.assign pw (emul (ev pw) (ev B))).exec)^[k] (Function.update σ pw 1) = Function.update σ pw (σ B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [LS.exec, Function.update_of_ne (Ne.symm hB), pow_succ]

theorem exec_powL (pw B t : Fin a) (hB : pw ≠ B) (ht : pw ≠ t) (σ : Fin a → ℕ) :
    (powL pw B t).exec σ = Function.update σ pw (σ B ^ σ t) := by
  simp only [powL, LS.exec, ev_eval, ec_eval]
  rw [Function.update_of_ne (Ne.symm ht)]
  exact iter_powBody pw B hB σ _

/-- `dst := ⌊X / Bᵗ⌋ mod B` (entry `t` of the array in `X`), with scratch `pw`. -/
def getL (dst X B t pw : Fin a) : LS a :=
  .seq (powL pw B t) (.seq (.assign dst (emod (ediv (ev X) (ev pw)) (ev B))) (.assign pw (ec 0)))

theorem exec_getL (dst X B t pw : Fin a) (hB : pw ≠ B) (ht : pw ≠ t) (hX : pw ≠ X) (hd : dst ≠ pw)
    (σ : Fin a → ℕ) (h0 : σ pw = 0) :
    (getL dst X B t pw).exec σ = Function.update σ dst (σ X / σ B ^ σ t % σ B) := by
  simp only [getL, LS.exec, exec_powL pw B t hB ht]
  funext j
  simp only [Function.update_apply, emod_eval, ediv_eval, ev_eval, ec_eval]
  by_cases hj : j = pw
  · subst hj; simp [hd.symm, h0]
  · by_cases hj' : j = dst
    · subst hj'; simp [hj, hd, Ne.symm hX, Ne.symm hB]
    · simp [hj, hj']

/-- Entry `t` of the array in `X` := `v`, with scratch `pw`. -/
def setL (X B t v pw : Fin a) : LS a :=
  .seq (powL pw B t) (.seq (.assign X (eadd (esub (ev X) (emul (emod (ediv (ev X) (ev pw)) (ev B)) (ev pw)))
    (emul (ev v) (ev pw)))) (.assign pw (ec 0)))

theorem exec_setL (X B t v pw : Fin a) (hB : pw ≠ B) (ht : pw ≠ t) (hX : pw ≠ X) (hv : pw ≠ v)
    (σ : Fin a → ℕ) (h0 : σ pw = 0) :
    (setL X B t v pw).exec σ = Function.update σ X
      (σ X - σ X / σ B ^ σ t % σ B * σ B ^ σ t + σ v * σ B ^ σ t) := by
  simp only [setL, LS.exec, exec_powL pw B t hB ht]
  funext j
  simp only [Function.update_apply, eadd_eval, esub_eval, emul_eval, emod_eval, ediv_eval, ev_eval, ec_eval]
  by_cases hj : j = pw
  · subst hj; simp [hX, h0]
  · by_cases hj' : j = X
    · subst hj'; simp [hj, Ne.symm hX, Ne.symm hB, Ne.symm hv]
    · simp [hj, hj']

/-! ### Operation counts and bits of the array programs -/

theorem pow_le_pow_of_le' (B : ℕ) {j t : ℕ} (h : j ≤ t) (hj : 1 ≤ j) : B ^ j ≤ B ^ t ∨ B = 0 := by
  rcases Nat.eq_zero_or_pos B with hB | hB
  · right; exact hB
  · left; exact Nat.pow_le_pow_right hB h

theorem size_pow_le (B : ℕ) {j t : ℕ} (h : j ≤ t) (hj : 1 ≤ j) : Nat.size (B ^ j) ≤ Nat.size (B ^ t) := by
  rcases pow_le_pow_of_le' B h hj with h' | h'
  · exact Nat.size_le_size h'
  · subst h'; rw [zero_pow (by omega)]; simp

theorem steps_powL (pw B t : Fin a) (ht : pw ≠ t) (σ : Fin a → ℕ) : (powL pw B t).steps σ ≤ 12 * σ t + 6 := by
  have h := LSK.steps_rep_le (ev t) (LS.assign pw (emul (ev pw) (ev B))) (Function.update σ pw 1) 6
    (fun j _ => by simp [LS.steps, emul, ev, RM.LE.steps])
  have he : (ev t : RM.LE a).eval (Function.update σ pw 1) = σ t := by simp [Function.update_of_ne (Ne.symm ht)]
  show (LS.assign pw (ec 1)).steps σ + (LS.rep (ev t) (LS.assign pw (emul (ev pw) (ev B)))).steps
    (Function.update σ pw 1) ≤ _
  rw [he] at h
  simp only [LS.steps, ec, ev, RM.LE.steps] at h ⊢
  omega

/-- Closing bit goals: each value is at most `V`. -/
theorem size_le_max1 {x V : ℕ} (h : x ≤ V) : Nat.size x ≤ max 1 (Nat.size V) := le_max_of_le_right (Nat.size_le_size h)

theorem mb_powL (pw B t : Fin a) (hB : pw ≠ B) (ht : pw ≠ t) (σ : Fin a → ℕ) :
    (powL pw B t).mb σ ≤ max 1 (Nat.size (σ B ^ σ t)) := by
  rw [powL, LS.mb]
  refine max_le (by simp [LS.mb, ec, RM.LE.mb]) ?_
  refine (LSK.mb_rep_le (ev t) (LS.assign pw (emul (ev pw) (ev B))) (Function.update σ pw 1)
    (max 1 (Nat.size (σ B ^ σ t))) fun j hj => ?_).trans (max_le (by simp [ev, RM.LE.mb]) le_rfl)
  rw [ev_eval, Function.update_of_ne (Ne.symm ht)] at hj
  rw [iter_powBody pw B hB σ j]
  simp only [LS.mb, emul, ev, RM.LE.mb, BOp.f, RM.LE.eval, Function.update_self, Function.update_of_ne (Ne.symm hB)]
  rw [← pow_succ]
  simp only [max_self, zero_le, max_eq_right]
  exact le_max_of_le_right (size_pow_le _ (by omega) (by omega))

theorem steps_getL (dst X B t pw : Fin a) (ht : pw ≠ t) (σ : Fin a → ℕ) :
    (getL dst X B t pw).steps σ ≤ 12 * σ t + 18 := by
  have := steps_powL pw B t ht σ
  simp only [getL, LS.steps, emod, ediv, ev, ec, RM.LE.steps]
  omega

theorem mb_getL (dst X B t pw : Fin a) (hB : pw ≠ B) (ht : pw ≠ t) (hX : pw ≠ X) (σ : Fin a → ℕ) :
    (getL dst X B t pw).mb σ ≤ max 1 (Nat.size (σ B ^ σ t + σ X)) := by
  simp only [getL, LS.mb, max_le_iff]
  refine ⟨(mb_powL pw B t hB ht σ).trans (max_le_max le_rfl (Nat.size_le_size (by omega))), ?_, ?_⟩
  · rw [exec_powL pw B t hB ht]
    simp only [emod, ediv, ev, RM.LE.mb, BOp.f, RM.LE.eval, Function.update_self, Function.update_of_ne (Ne.symm hX),
      Function.update_of_ne (Ne.symm hB), max_le_iff]
    have h1 : σ X / σ B ^ σ t ≤ σ X := Nat.div_le_self _ _
    have h2 : σ X / σ B ^ σ t % σ B ≤ σ X := (Nat.mod_le _ _).trans h1
    repeat' apply And.intro
    all_goals first | exact Nat.zero_le _ | exact size_le_max1 (by omega) | simp
  · simp [ec, RM.LE.mb]

theorem steps_setL (X B t v pw : Fin a) (ht : pw ≠ t) (σ : Fin a → ℕ) :
    (setL X B t v pw).steps σ ≤ 12 * σ t + 40 := by
  have := steps_powL pw B t ht σ
  simp only [setL, LS.steps, eadd, esub, emul, emod, ediv, ev, ec, RM.LE.steps]
  omega

theorem mb_setL (X B t v pw : Fin a) (hB : pw ≠ B) (ht : pw ≠ t) (hX : pw ≠ X) (hv : pw ≠ v) (σ : Fin a → ℕ) :
    (setL X B t v pw).mb σ ≤ max 1 (Nat.size (σ B ^ σ t + σ X + σ v * σ B ^ σ t)) := by
  simp only [setL, LS.mb, max_le_iff]
  refine ⟨(mb_powL pw B t hB ht σ).trans (max_le_max le_rfl (Nat.size_le_size (by omega))), ?_, ?_⟩
  · rw [exec_powL pw B t hB ht]
    simp only [eadd, esub, emul, emod, ediv, ev, RM.LE.mb, BOp.f, RM.LE.eval, Function.update_self,
      Function.update_of_ne (Ne.symm hX), Function.update_of_ne (Ne.symm hB), Function.update_of_ne (Ne.symm hv),
      max_le_iff]
    set P := σ B ^ σ t
    have h1 : σ X / P ≤ σ X := Nat.div_le_self _ _
    have h3 : σ X / P % σ B * P ≤ σ X := (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self _ _)
    have h2 : σ X / P % σ B ≤ σ X := (Nat.mod_le _ _).trans h1
    repeat' apply And.intro
    all_goals first | exact Nat.zero_le _ | exact size_le_max1 (by omega) | simp
  · simp [ec, RM.LE.mb]

/-! ### Operation counts and bits of scans -/

theorem steps_scanL (pr : ℕ → Bool) (σ : Fin a → ℕ) (SP : ℕ)
    (hci : c ≠ i) (hsi : s ≠ i) (hcs : c ≠ s) (hbi : b ≠ i) (hbc : b ≠ c) (hbs : b ≠ s) (hri : r ≠ i) (hrc : r ≠ c)
    (hrs : r ≠ s) (hrb : r ≠ b) (hNi : N ≠ i) (hNc : N ≠ c) (hNs : N ≠ s) (hb0 : σ b = 0)
    (hP : ∀ cv sv t, cv ≤ t → sv ≤ t → t < σ N → P.exec (scSt σ i c s cv sv t) = Function.update (scSt σ i c s cv sv t) b (pr t).toNat)
    (hPs : ∀ cv sv t, cv ≤ t → sv ≤ t → t < σ N → P.steps (scSt σ i c s cv sv t) ≤ SP) :
    (scanL P i c r s b N).steps σ ≤ 12 + σ N * (SP + 80) := by
  have hN : (ev N : RM.LE a).eval (scSt σ i c s 0 0 0) = σ N := by
    simp [scSt, Function.update_of_ne hNi, Function.update_of_ne hNs, Function.update_of_ne hNc]
  have h := LSK.steps_rep_le (ev N) (scanBody P i c r s b) (scSt σ i c s 0 0 0) (SP + 74) (fun j hj => by
    rw [hN] at hj
    rw [iter_scanBody pr σ hci hsi hcs hbi hbc hbs hri hrc hrs hrb hb0 hP j hj.le]
    have := hPs (Nat.count (fun t => pr t = true) j) (scSel pr (σ r) j) j (Nat.count_le _) (scSel_le _ _ _) hj
    simp only [scanBody, LS.steps, ev, ec, eadd, eeq, eeqz, epos, elt, esub, RM.LE.steps]
    split_ifs <;> (try simp only [LS.steps]) <;> omega)
  rw [hN] at h
  show (LS.assign c (ec 0)).steps σ + ((LS.assign s (ec 0)).steps _ + ((LS.assign i (ec 0)).steps _ +
    (LS.rep (ev N) (scanBody P i c r s b)).steps (scSt σ i c s 0 0 0))) ≤ _
  simp only [LS.steps, ec, ev, RM.LE.steps] at h ⊢
  nlinarith

/-- A state that agrees with `σ` or is at most `V` in each register. -/
theorem msz_le_of (σ σ' : Fin a → ℕ) (V : ℕ) (h : ∀ j, σ' j = σ j ∨ σ' j ≤ V) :
    msz σ' ≤ max (msz σ) (Nat.size V) := by
  refine Finset.sup_le fun j _ => ?_
  rcases h j with h | h
  · rw [h]; exact le_max_of_le_left (size_le_msz σ j)
  · exact le_max_of_le_right (Nat.size_le_size h)

theorem reach_scanL (pr : ℕ → Bool) (σ : Fin a → ℕ) (W : ℕ)
    (hci : c ≠ i) (hsi : s ≠ i) (hcs : c ≠ s) (hbi : b ≠ i) (hbc : b ≠ c) (hbs : b ≠ s) (hri : r ≠ i) (hrc : r ≠ c)
    (hrs : r ≠ s) (hrb : r ≠ b) (hNi : N ≠ i) (hNc : N ≠ c) (hNs : N ≠ s) (hb0 : σ b = 0)
    (hP : ∀ cv sv t, cv ≤ t → sv ≤ t → t < σ N → P.exec (scSt σ i c s cv sv t) = Function.update (scSt σ i c s cv sv t) b (pr t).toNat)
    (hW : msz σ ≤ W) (hW1 : 1 ≤ W)
    (hPr : ∀ cv sv t, cv ≤ t → sv ≤ t → t < σ N → P.Reach W (scSt σ i c s cv sv t)) :
    (scanL P i c r s b N).Reach W σ := by
  have hN : (ev N : RM.LE a).eval (scSt σ i c s 0 0 0) = σ N := by
    simp [scSt, Function.update_of_ne hNi, Function.update_of_ne hNs, Function.update_of_ne hNc]
  have hNW : Nat.size (σ N) ≤ W := (size_le_msz σ N).trans hW
  have hV : ∀ σ' : Fin a → ℕ, (∀ j, σ' j = σ j ∨ σ' j ≤ max (σ N) 1) → msz σ' ≤ W := fun σ' h' =>
    (msz_le_of σ σ' _ h').trans (max_le hW (by
      rcases le_total (σ N) 1 with h1 | h1
      · rw [max_eq_right h1]; simpa using hW1
      · rw [max_eq_left h1]; exact hNW))
  have hic := hci.symm; have his := hsi.symm; have hsc := hcs.symm; have hib := hbi.symm; have hcb := hbc.symm
  have hsb := hbs.symm
  refine ⟨hW, hV _ (fun j => ?_), hV _ (fun j => ?_), ⟨hV _ (fun j => ?_), fun T hT => ?_⟩⟩
  · simp only [LS.exec, ec_eval, Function.update_apply]; split_ifs <;> simp
  · simp only [LS.exec, ec_eval, Function.update_apply]; split_ifs <;> simp
  · simp only [LS.exec, ec_eval, Function.update_apply]; split_ifs <;> simp
  · change T < (ev N : RM.LE a).eval (scSt σ i c s 0 0 0) at hT
    change LS.Reach W _ ((scanBody P i c r s b).exec^[T] (scSt σ i c s 0 0 0))
    rw [hN] at hT
    rw [iter_scanBody pr σ hci hsi hcs hbi hbc hbs hri hrc hrs hrb hb0 hP T hT.le]
    have hcT : Nat.count (fun t => pr t = true) T ≤ T := Nat.count_le _
    have hsT := scSel_le pr (σ r) T
    simp only [scanBody, LS.Reach, LS.exec, hP _ _ T hcT hsT hT]
    refine ⟨hPr _ _ _ hcT hsT hT, ?_⟩
    have hbound : ∀ x, x ≤ T + 1 → x ≤ max (σ N) 1 := fun x hx => by omega
    have hNW1 : Nat.size (max (σ N) 1) ≤ W := by
      rcases le_total (σ N) 1 with h1 | h1
      · rw [max_eq_right h1]; simpa using hW1
      · rw [max_eq_left h1]; exact hNW
    have hbase : msz (scSt σ i c s (Nat.count (fun t => pr t = true) T) (scSel pr (σ r) T) T) ≤ W := by
      apply hV; intro j; simp only [scSt, Function.update_apply]; split_ifs <;> first | (left; rfl) | (right; omega)
    split_ifs <;>
    · repeat' apply And.intro
      all_goals try (repeat (first | exact hbase | refine RM.msz_update_le' ?_ _ ?_))
      all_goals first
        | trivial
        | exact hbase
        | (refine (Nat.size_le_size ?_).trans hNW1
           try simp only [scSt, ev_eval, ec_eval, eadd_eval, Function.update_apply, hci, hsi, hcs, hbi, hbc, hbs, hic,
             his, hsc, hib, hcb, hsb, ite_false, ite_true]
           first | omega | (cases pr T <;> simp))
/-! ### Reached states of the array programs -/

theorem size_pow_lt_le {B j t W : ℕ} (hj : j ≤ t) (hW1 : 1 ≤ W) (hP : Nat.size (B ^ t) ≤ W) : Nat.size (B ^ j) ≤ W := by
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · subst h0; simpa using hW1
  · exact (size_pow_le B hj h0).trans hP

theorem reach_powL (pw B t : Fin a) (hB : pw ≠ B) (ht : pw ≠ t) (σ : Fin a → ℕ) {W : ℕ} (hW : msz σ ≤ W)
    (hW1 : 1 ≤ W) (hP : Nat.size (σ B ^ σ t) ≤ W) : (powL pw B t).Reach W σ := by
  refine ⟨hW, RM.msz_update_le' hW _ (by simpa using hW1), fun j hj => ?_⟩
  change j < (ev t : RM.LE a).eval (Function.update σ pw 1) at hj
  rw [ev_eval, Function.update_of_ne (Ne.symm ht)] at hj
  change msz (((LS.assign pw (emul (ev pw) (ev B))).exec)^[j] (Function.update σ pw 1)) ≤ W
  rw [iter_powBody pw B hB σ j]
  exact RM.msz_update_le' hW _ (size_pow_lt_le hj.le hW1 hP)

theorem reach_getL (dst X B t pw : Fin a) (hB : pw ≠ B) (ht : pw ≠ t) (hX : pw ≠ X) (σ : Fin a → ℕ) {W : ℕ}
    (hW : msz σ ≤ W) (hW1 : 1 ≤ W) (hP : Nat.size (σ B ^ σ t) ≤ W) : (getL dst X B t pw).Reach W σ := by
  refine ⟨reach_powL pw B t hB ht σ hW hW1 hP, ?_, ?_⟩
  · rw [exec_powL pw B t hB ht]; exact RM.msz_update_le' hW _ hP
  · rw [exec_powL pw B t hB ht]
    refine RM.msz_update_le' (RM.msz_update_le' hW _ hP) _ ?_
    simp only [emod_eval, ediv_eval, ev_eval, Function.update_self, Function.update_of_ne (Ne.symm hX),
      Function.update_of_ne (Ne.symm hB)]
    exact (Nat.size_le_size ((Nat.mod_le _ _).trans (Nat.div_le_self _ _))).trans ((size_le_msz σ X).trans hW)

theorem reach_setL (X B t v pw : Fin a) (hB : pw ≠ B) (ht : pw ≠ t) (hX : pw ≠ X) (hv : pw ≠ v) (σ : Fin a → ℕ)
    {W : ℕ} (hW : msz σ ≤ W) (hW1 : 1 ≤ W) (hP : Nat.size (σ B ^ σ t) ≤ W)
    (hXv : Nat.size (σ X + σ v * σ B ^ σ t) ≤ W) : (setL X B t v pw).Reach W σ := by
  refine ⟨reach_powL pw B t hB ht σ hW hW1 hP, ?_, ?_⟩
  · rw [exec_powL pw B t hB ht]; exact RM.msz_update_le' hW _ hP
  · rw [exec_powL pw B t hB ht]
    refine RM.msz_update_le' (RM.msz_update_le' hW _ hP) _ ?_
    simp only [eadd_eval, esub_eval, emul_eval, emod_eval, ediv_eval, ev_eval, Function.update_self,
      Function.update_of_ne (Ne.symm hX), Function.update_of_ne (Ne.symm hB), Function.update_of_ne (Ne.symm hv)]
    exact (Nat.size_le_size (by omega)).trans hXv

theorem msz_le_size_of_le {σ : Fin a → ℕ} {V : ℕ} (h : ∀ k, σ k ≤ V) : msz σ ≤ Nat.size V :=
  Finset.sup_le fun k _ => Nat.size_le_size (h k)

/-! ### Runs of the scans and array programs -/

theorem LS.Run.getL (dst X B t pw : Fin a) (hB : pw ≠ B) (ht : pw ≠ t) (hX : pw ≠ X) (hd : dst ≠ pw)
    {σ : Fin a → ℕ} (h0 : σ pw = 0) {W : ℕ} (hW : msz σ ≤ W) (hW1 : 1 ≤ W) (hP : Nat.size (σ B ^ σ t) ≤ W) :
    LS.Run (getL dst X B t pw) σ (Function.update σ dst (σ X / σ B ^ σ t % σ B)) (12 * σ t + 18) W :=
  ⟨exec_getL dst X B t pw hB ht hX hd σ h0, steps_getL dst X B t pw ht σ, reach_getL dst X B t pw hB ht hX σ hW hW1 hP⟩

theorem LS.Run.setL (X B t v pw : Fin a) (hB : pw ≠ B) (ht : pw ≠ t) (hX : pw ≠ X) (hv : pw ≠ v)
    {σ : Fin a → ℕ} (h0 : σ pw = 0) {W : ℕ} (hW : msz σ ≤ W) (hW1 : 1 ≤ W) (hP : Nat.size (σ B ^ σ t) ≤ W)
    (hXv : Nat.size (σ X + σ v * σ B ^ σ t) ≤ W) :
    LS.Run (setL X B t v pw) σ (Function.update σ X (σ X - σ X / σ B ^ σ t % σ B * σ B ^ σ t + σ v * σ B ^ σ t))
      (12 * σ t + 40) W :=
  ⟨exec_setL X B t v pw hB ht hX hv σ h0, steps_setL X B t v pw ht σ, reach_setL X B t v pw hB ht hX hv σ hW hW1 hP hXv⟩

theorem LS.Run.scanL (pr : ℕ → Bool) {σ : Fin a → ℕ} {SP W : ℕ}
    (hci : c ≠ i) (hsi : s ≠ i) (hcs : c ≠ s) (hbi : b ≠ i) (hbc : b ≠ c) (hbs : b ≠ s) (hri : r ≠ i) (hrc : r ≠ c)
    (hrs : r ≠ s) (hrb : r ≠ b) (hNi : N ≠ i) (hNc : N ≠ c) (hNs : N ≠ s) (hb0 : σ b = 0)
    (hP : ∀ cv sv t, cv ≤ t → sv ≤ t → t < σ N → P.exec (scSt σ i c s cv sv t) = Function.update (scSt σ i c s cv sv t) b (pr t).toNat)
    (hPR : ∀ cv sv t, cv ≤ t → sv ≤ t → t < σ N →
      LS.Run P (scSt σ i c s cv sv t) (Function.update (scSt σ i c s cv sv t) b (pr t).toNat) SP W)
    (hW : msz σ ≤ W) (hW1 : 1 ≤ W) :
    LS.Run (scanL P i c r s b N) σ
      (scSt σ i c s (Nat.count (fun t => pr t = true) (σ N)) (scSel pr (σ r) (σ N)) (σ N)) (12 + σ N * (SP + 80)) W :=
  ⟨exec_scanL pr σ hci hsi hcs hbi hbc hbs hri hrc hrs hrb hNi hNc hNs hb0 hP,
    steps_scanL pr σ SP hci hsi hcs hbi hbc hbs hri hrc hrs hrb hNi hNc hNs hb0 hP
      (fun cv sv t h1 h2 ht => (hPR cv sv t h1 h2 ht).steps),
    reach_scanL pr σ W hci hsi hcs hbi hbc hbs hri hrc hrs hrb hNi hNc hNs hb0 hP hW hW1
      (fun cv sv t h1 h2 ht => (hPR cv sv t h1 h2 ht).reach)⟩

end Kit

end

end FullParams

end RegularSampling
