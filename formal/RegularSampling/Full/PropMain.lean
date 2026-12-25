/-
  The proposal machine: setup, the mixing coin, the two loops, and cleanup.

  From the node registers (`n, d, E, A, u`, everything else `0`), `propRS`
  1. writes `k₀ = resDeg u` (the residual-degree program `rdL`, renamed) and `L = |cands|` (the node reader through
     the wrapper), and raises the loop flag;
  2. tosses `Bernoulli(19/20)` (the machine `bernRS`, renamed onto scratch registers);
  3. runs the weighted loop on heads and the uniform loop on tails;
  4. clears `t, k, L`, leaving the chosen set's code in body register `7`.
-/
import RegularSampling.Full.PropUni
import RegularSampling.Machine.RM.NodeResDeg

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### Renaming helpers -/

theorem merge_update {a b : ℕ} {f : Fin a → Fin b} (hf : Function.Injective f) (τ : Fin b → ℕ) (i : Fin a) (v : ℕ) :
    merge f τ (Function.update (τ ∘ f) i v) = Function.update τ (f i) v := by
  funext j
  by_cases hj : ∃ i', f i' = j
  · obtain ⟨i', rfl⟩ := hj
    rw [merge_apply hf]
    by_cases h : i' = i
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne (fun h' => h (hf h'))]; rfl
  · push_neg at hj
    rw [merge_apply_of τ _ hj, Function.update_of_ne (fun h => hj i h.symm)]

theorem mszOut_le {a b : ℕ} (f : Fin a → Fin b) (τ : Fin b → ℕ) : mszOut f τ ≤ msz τ :=
  Finset.sup_le fun j _ => by split_ifs <;> [exact Nat.zero_le _; exact size_le_msz τ j]

/-! ### Setup: the residual degree of `u` -/

/-- `rdL`'s registers in the proposal layout: the node, `u`, the result in `k`, scratch in `13–18`. -/
def fR : Fin 12 → Fin (7 + 64) :=
  ![PR 0, PR 1, PR 2, PR 3, PR 4, PR 6, PR 13, PR 14, PR 15, PR 16, PR 17, PR 18]

theorem fR_inj : Function.Injective fR := by decide

/-- The node's registers before the proposal. -/
def Pin (n d E A u : ℕ) : Fin (7 + 64) → ℕ := Fin.append (cr 0 0 0 0 0 0 0) (propB n d E A u 0)

theorem Pin_fR (n d E A u : ℕ) : Pin n d E A u ∘ fR = Comp.rdS n d E A u 0 0 0 0 0 0 0 := by
  funext i; fin_cases i <;> simp [Pin, fR, propB]

theorem rdS_upd5 (n d E A u k₀ : ℕ) :
    Comp.rdS n d E A u k₀ 0 0 0 0 0 0 = Function.update (Comp.rdS n d E A u 0 0 0 0 0 0 0) 5 k₀ := by
  funext i; fin_cases i <;> rfl

theorem msz_Pin {n d E A u : ℕ} (hd : d ≤ n) (hE : E < 2 ^ n) (hA : A < 2 ^ (n * n)) (hu : u ≤ n) (hn : 1 ≤ n) :
    msz (Pin n d E A u) ≤ n * n + n :=
  (msz_append_cr _ _ 1 fun i => by fin_cases i <;> simp).trans
    (max_le (by nlinarith) (msz_propB hd hE hA hu (Nat.zero_le _)))

/-- The residual-degree program in the proposal layout. -/
def rdLS : LS (7 + 64) := Comp.rdL.rename fR

theorem rdLS_run {n d : ℕ} (v : RegNode n) (u : Fin n) (hd : d ≤ n) :
    LS.Run rdLS (Pin n d (encE v.E) (encA v.A) u)
      (Function.update (Pin n d (encE v.E) (encA v.A) u) (PR 6) (v.resDeg d u)) (72 * n + 60)
      (4 * (n * n + n + 1) + 6) := by
  have hu : (u : ℕ) < n := u.2
  have hn : 1 ≤ n := by omega
  have hE := encE_lt v.E
  have hA := encA_lt v.A
  have hM := msz_Pin hd hE hA hu.le hn
  have h1 : LS.Run Comp.rdL (Pin n d (encE v.E) (encA v.A) u ∘ fR)
      (Comp.rdS n d (encE v.E) (encA v.A) u (v.resDeg d u) 0 0 0 0 0 0) (72 * n + 60)
      (4 * (n * n + n + 1) + 6) := by
    rw [Pin_fR]
    refine LS.Run.of_mb (Comp.exec_rdL_node d v u) ((Comp.steps_rdL _ _ _ _ _).trans (by omega))
      (Comp.mb_rdL n d _ _ u (n * n + n + 1) le_rfl ((size_le_self'' d).trans (by nlinarith))
        ((size_le_of_lt_pow hE).trans (by nlinarith)) ((size_le_of_lt_pow hA).trans (by omega)) hu) ?_
    refine RM.msz_le_of _ _ fun i => ?_
    have s1 := (size_le_self'' n).trans (by nlinarith : n ≤ 4 * (n * n + n + 1) + 6)
    have s2 := (size_le_self'' d).trans (by nlinarith : d ≤ 4 * (n * n + n + 1) + 6)
    have s3 := (size_le_of_lt_pow hE).trans (by nlinarith : n ≤ 4 * (n * n + n + 1) + 6)
    have s4 := (size_le_of_lt_pow hA).trans (by nlinarith : n * n ≤ 4 * (n * n + n + 1) + 6)
    have s5 := (size_le_self'' (u : ℕ)).trans (by nlinarith : (u : ℕ) ≤ 4 * (n * n + n + 1) + 6)
    fin_cases i <;> simp [Comp.rdS] <;> assumption
  have h2 := LS.Run.rename fR_inj h1 ((mszOut_le fR _).trans (by omega))
  rw [rdS_upd5, ← Pin_fR, merge_update fR_inj] at h2
  exact h2

/-! ### Setup: states -/

theorem stP_propB0 (n d E A u L : ℕ) : stP (propB n d E A u L) 0 0 0 0 = propB n d E A u L := by
  funext i; simp only [stP, Function.update_apply]; split_ifs <;> subst_vars <;> rfl

theorem stP_upd9 (σ₀ : Fin 64 → ℕ) (t k s f L : ℕ) :
    Function.update (stP σ₀ t k s f) 9 L = stP (Function.update σ₀ 9 L) t k s f := by
  funext i; simp only [stP, Function.update_apply]; split_ifs <;> simp_all

theorem propB_upd9 (n d E A u L L' : ℕ) : Function.update (propB n d E A u L) 9 L' = propB n d E A u L' := by
  funext i; simp only [propB, Function.update_apply]; split_ifs <;> simp_all

theorem Pin_eq (n d E A u : ℕ) : Pin n d E A u = Fin.append (cr 0 0 0 0 0 0 0) (stP (propB n d E A u 0) 0 0 0 0) := by
  rw [stP_propB0]; rfl

/-! ### Setup: the number of candidates -/

/-- Inputs of the node reader: the node. -/
def inpL : Fin 40 → Option (Fin (7 + 64)) := fun x =>
  if x = 32 then some (PR 0) else if x = 33 then some (PR 1) else if x = 34 then some (PR 2) else
  if x = 35 then some (PR 3) else if x = 36 then some (PR 4) else none

theorem inpL_ok : ∀ x r, inpL x = some r → (∀ i, Fin.natAdd 7 (eσ i) ≠ r) ∧ r ≠ Fin.natAdd 7 10 := by
  intro x r h
  unfold inpL at h
  split_ifs at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact ⟨fun i => PR_eσ_ne (by decide), by decide⟩

/-- `L := |cands|`: the node reader through the wrapper. -/
def Lwrap : LS (7 + 64) := HL.hlWrap (fun i => PR (eσ i)) inpL (PR 10) KxA HL.parseP 24 (PR 9) (PR 11)

def SL (n : ℕ) : ℕ := KxA.steps + 12 * κA n + HL.parseS (n + 1) n + 9 * 51 + 40

theorem Lwrap_run {n d : ℕ} (v : RegNode n) (u : Fin n) (hd : d ≤ n) {k₀ : ℕ} (hk : k₀ ≤ n) :
    LS.Run Lwrap (Fin.append (cr 0 0 0 0 0 0 0) (stP (propB n d (encE v.E) (encA v.A) u 0) 0 k₀ 0 0))
      (Fin.append (cr 0 0 0 0 0 0 0) (stP (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) 0 k₀ 0 0))
      (SL n) (WA n) := by
  have hu : (u : ℕ) < n := u.2
  have hn : 1 ≤ n := by omega
  set σ₀ := propB n d (encE v.E) (encA v.A) u 0 with hσ₀
  set τ := Fin.append (cr 0 0 0 0 0 0 0) (stP σ₀ 0 k₀ 0 0) with hτ
  have hE := encE_lt v.E
  have hA := encA_lt v.A
  have hκ : n * n + n ≤ κA n := by unfold κA; omega
  have hpow : ∀ x, x ≤ n * n + n → 2 ^ x ≤ 2 ^ κA n := fun x hx => Nat.pow_le_pow_right (by norm_num) (hx.trans hκ)
  have c0 : ∀ i, cr 0 0 0 0 0 0 0 i ≤ 1 := cr_le_one (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hmτ : msz τ ≤ n * n + n := msz_node hd hE hA hu.le (Nat.zero_le _) hn _ c0 (by omega) hk
    (Nat.one_le_two_pow) (by omega)
  have B : HL.ParseOK n d (encE v.E) (encA v.A) u (2 ^ κA n) (n + 1) :=
    ⟨by have := hpow n (by nlinarith); omega, by have := hpow (n * n) (by omega); omega,
      by have := hpow n (by nlinarith); have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
         have h2 : 2 ^ (n + 1) ≤ 2 ^ κA n := Nat.pow_le_pow_right (by norm_num) (by unfold κA; nlinarith)
         omega,
      by have := hpow n (by nlinarith); have := Nat.lt_two_pow_self (n := n); omega,
      by have h2 : 2 ^ (n + 1) ≤ 2 ^ κA n := Nat.pow_le_pow_right (by norm_num) (by unfold κA; nlinarith)
         have : n + 3 ≤ 2 ^ (n + 1) := by
           have := Nat.lt_two_pow_self (n := n); rw [pow_succ]; omega
         omega,
      by have := hpow n (by nlinarith); have := Nat.lt_two_pow_self (n := n); omega, by omega⟩
  have hT := HL.parseP_HT B
  have hz : ∀ i, τ (PR (eσ i)) = 0 := fun i => by
    rw [hτ, Fin.append_right, stP_high _ _ _ _ _ (by show 9 ≤ 13 + (i : ℕ); omega), hσ₀,
      propB_high _ _ _ _ _ _ (by show 10 ≤ 13 + (i : ℕ); omega)]
  have hτT : τ (PR 10) = 0 := by
    rw [hτ, Fin.append_right, stP_high _ _ _ _ _ (by decide), hσ₀, propB_high _ _ _ _ _ _ (by decide)]
  have hst : ∀ i : Fin 64, (i : ℕ) < 5 → τ (PR i) = σ₀ i := fun i hi => by
    rw [hτ, Fin.append_right]
    have h5 : i ≠ 5 := fun h => by subst h; simp at hi
    have h6 : i ≠ 6 := fun h => by subst h; simp at hi
    have h7 : i ≠ 7 := fun h => by subst h; simp at hi
    have h8 : i ≠ 8 := fun h => by subst h; simp at hi
    simp [stP, Function.update_apply, h5, h6, h7, h8]
  have hτ0 : τ (PR 0) = n := by rw [hst 0 (by decide)]; rfl
  have hK : KxA.eval (Function.update τ (PR 10) 1) = κA n := by
    simp only [KxA, RM.LE.eval, BOp.f, Function.update_of_ne (show PR 0 ≠ PR 10 by decide), hτ0, κA]
  have hg := good_initSt (b := 6) (L := n + 1) inpL τ (hpow _ hmτ)
  have hpre : HL.PIn n d (encE v.E) (encA v.A) u (HL.initSt (b := 6) inpL τ) := by
    have v32 : HL.srcV inpL τ 32 = n := by rw [srcV_some (inp := inpL) (x := 32) (r := PR 0) rfl τ, hτ0]
    have v33 : HL.srcV inpL τ 33 = d := by rw [srcV_some (inp := inpL) (x := 33) (r := PR 1) rfl τ, hst 1 (by decide)]; rfl
    have v34 : HL.srcV inpL τ 34 = encE v.E := by
      rw [srcV_some (inp := inpL) (x := 34) (r := PR 2) rfl τ, hst 2 (by decide)]; rfl
    have v35 : HL.srcV inpL τ 35 = encA v.A := by
      rw [srcV_some (inp := inpL) (x := 35) (r := PR 3) rfl τ, hst 3 (by decide)]; rfl
    have v36 : HL.srcV inpL τ 36 = u := by rw [srcV_some (inp := inpL) (x := 36) (r := PR 4) rfl τ, hst 4 (by decide)]; rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [HL.initSt]
    · rw [v32]
    · rw [v33]
    · rw [v34]
    · rw [v35]
    · rw [v36]
  obtain ⟨hrun, hpost⟩ := HL.hlWrap_run (O := 2 ^ κA n) (L := n + 1) (fun i => PR (eσ i)) embR_inj inpL (PR 10) KxA
    HL.parseP 24 (PR 9) (PR 11) (fun i => PR_eσ_ne (by decide)) (fun i => PR_eσ_ne (by decide))
    (fun i => PR_eσ_ne (by decide)) (by decide) (by decide) (by decide) inpL_ok τ hz hτT hK rfl hT hg hpre
  rw [hpost.2.2.2.1, ← HL.clF_length, clF_length_enc] at hrun
  have e1 : (((v.cands d u).card : ℕ) : ℤ).toNat = (v.cands d u).card := Int.toNat_natCast _
  have e2 : (-(((v.cands d u).card : ℕ) : ℤ)).toNat = 0 := by omega
  rw [e1, e2, hτ, append_update_PR, append_update_PR, stP_upd9, propB_upd9,
    Function.update_eq_self_iff.2 (by rw [stP_high _ _ _ _ _ (by decide), propB_high _ _ _ _ _ _ (by decide)])]
    at hrun
  exact hrun.mono (by unfold SL; norm_num) (max_le_max hmτ le_rfl)

/-! ### The mixing coin's registers -/

/-- `bernRS`'s registers: body registers `13–21` (`N = 19` in `13`, `D = 20` in `14`, the result in `16`). -/
def gB : Fin 9 → Fin 64 := ![13, 14, 15, 16, 17, 18, 19, 20, 21]

def fB : Fin 9 → Fin (7 + 64) := fun i => PR (gB i)

theorem fB_inj : Function.Injective fB := by decide

theorem comp_fB (σ : Fin 64 → ℕ) : Fin.append (cr 0 0 0 0 0 0 0) σ ∘ fB = σ ∘ gB := by
  funext i; simp only [Function.comp_apply, fB, PR, Fin.append_right]

/-- The body registers around the mixing coin. -/
def bQ (σ : Fin 64 → ℕ) (x : ℕ) : Fin 64 → ℕ :=
  Function.update (Function.update (Function.update σ 13 19) 14 20) 16 x

/-- `N := 19; D := 20`. -/
def bset : LS (7 + 64) := .seq (.assign (PR 13) (.const 19)) (.assign (PR 14) (.const 20))

/-- Clear the coin's registers. -/
def clr : LS (7 + 64) :=
  .seq (.assign (PR 13) (.const 0)) (.seq (.assign (PR 14) (.const 0)) (.assign (PR 16) (.const 0)))

/-- `k := resDeg u; L := |cands|; f := 1`. -/
def setup : LS (7 + 64) := .seq rdLS (.seq Lwrap (.assign (PR 8) (.const 1)))

/-- Before a loop: clear the coin, then set up. -/
def pre : LS (7 + 64) := .seq clr setup

/-- After the loops: `t := 0; k := 0; L := 0`. -/
def fin : LS (7 + 64) :=
  .seq (.assign (PR 5) (.const 0)) (.seq (.assign (PR 6) (.const 0)) (.assign (PR 9) (.const 0)))

/-- The proposal's output state: the chosen set's code in body register `7`. -/
def Pout (n d E A u : ℕ) (S : Finset (Fin n)) : Fin (7 + 64) → ℕ :=
  Fin.append (cr 0 0 0 0 0 0 0) (Function.update (propB n d E A u 0) 7 (encE S))

theorem bQ_clear (σ : Fin 64 → ℕ) (h13 : σ 13 = 0) (h14 : σ 14 = 0) (h16 : σ 16 = 0) (x : ℕ) :
    Function.update (Function.update (Function.update (bQ σ x) 13 0) 14 0) 16 0 = σ := by
  funext i; simp only [bQ, Function.update_apply]; split_ifs <;> simp_all

theorem bQ_zero (σ : Fin 64 → ℕ) (h16 : σ 16 = 0) :
    bQ σ 0 = Function.update (Function.update σ 13 19) 14 20 := by
  unfold bQ; exact Function.update_eq_self_iff.2 (by simp [Function.update_apply, h16])

/-- The common register bound of the proposal's deterministic blocks. -/
def WPr (n : ℕ) : ℕ := max (4 * (n * n + n + 1) + 6) (WA n)

theorem le_WPr (n : ℕ) : n * n + n + 5 ≤ WPr n := le_max_of_le_left (by nlinarith)

theorem msz_bQ {W : ℕ} {σ : Fin 64 → ℕ} (h : msz (Fin.append (cr 0 0 0 0 0 0 0) σ) ≤ W) (h5 : 5 ≤ W) {x : ℕ}
    (hx : x ≤ 1) : msz (Fin.append (cr 0 0 0 0 0 0 0) (bQ σ x)) ≤ W := by
  unfold bQ
  rw [← append_update_PR, ← append_update_PR, ← append_update_PR]
  have s19 : Nat.size 19 ≤ W := (show Nat.size 19 = 5 by decide) ▸ h5
  have s20 : Nat.size 20 ≤ W := (show Nat.size 20 = 5 by decide) ▸ h5
  have sx : Nat.size x ≤ W := (Nat.size_le.2 (by omega : x < 2 ^ 1)).trans (by omega)
  exact msz_update_le' (msz_update_le' (msz_update_le' h _ s19) _ s20) _ sx

theorem bset_run (σ : Fin 64 → ℕ) (h16 : σ 16 = 0) {W : ℕ} (hW : msz (Fin.append (cr 0 0 0 0 0 0 0) σ) ≤ W)
    (h5 : 5 ≤ W) :
    LS.Run bset (Fin.append (cr 0 0 0 0 0 0 0) σ) (Fin.append (cr 0 0 0 0 0 0 0) (bQ σ 0)) 6 W := by
  have r1 := LS.Run.assign (PR 13) (.const 19) hW
  have hW1 : msz (Function.update (Fin.append (cr 0 0 0 0 0 0 0) σ) (PR 13) 19) ≤ W :=
    msz_update_le' hW _ ((show Nat.size 19 = 5 by decide) ▸ h5)
  have r2 := LS.Run.assign (PR 14) (.const 20) hW1
  refine (r1.seq r2).congr_out ?_
  simp only [RM.LE.eval]
  rw [append_update_PR, append_update_PR, bQ_zero σ h16]

theorem clr_run (σ : Fin 64 → ℕ) (h13 : σ 13 = 0) (h14 : σ 14 = 0) (h16 : σ 16 = 0) {x W : ℕ}
    (hW : msz (Fin.append (cr 0 0 0 0 0 0 0) σ) ≤ W) (h5 : 5 ≤ W) (hx : x ≤ 1) :
    LS.Run clr (Fin.append (cr 0 0 0 0 0 0 0) (bQ σ x)) (Fin.append (cr 0 0 0 0 0 0 0) σ) 9 W := by
  have hW0 := msz_bQ hW h5 hx
  have r1 := LS.Run.assign (PR 13) (.const 0) hW0
  have hW1 := msz_update_le' hW0 (PR 13) (x := 0) (by simp)
  have r2 := LS.Run.assign (PR 14) (.const 0) hW1
  have hW2 := msz_update_le' hW1 (PR 14) (x := 0) (by simp)
  have r3 := LS.Run.assign (PR 16) (.const 0) hW2
  refine (r1.seq (r2.seq r3)).congr_out ?_
  simp only [RM.LE.eval]
  rw [append_update_PR, append_update_PR, append_update_PR, bQ_clear σ h13 h14 h16]

theorem resDeg_le_n {n d : ℕ} (v : RegNode n) (u : Fin n) (hd : d ≤ n) : v.resDeg d u ≤ n :=
  (Nat.sub_le _ _).trans hd

theorem cands_card_le {n d : ℕ} (v : RegNode n) (u : Fin n) : (v.cands d u).card ≤ n :=
  (Finset.card_le_univ _).trans (by simp)

theorem msz_body {n d : ℕ} (v : RegNode n) (u : Fin n) (hd : d ≤ n) {L t k s f : ℕ} (hL : L ≤ n) (ht : t ≤ n)
    (hk : k ≤ n) (hs : s < 2 ^ n) (hf : f ≤ 1) :
    msz (Fin.append (cr 0 0 0 0 0 0 0) (stP (propB n d (encE v.E) (encA v.A) u L) t k s f)) ≤ WPr n :=
  (msz_node hd (encE_lt v.E) (encA_lt v.A) u.2.le hL (by have := u.2; omega) _
    (cr_le_one (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) ht hk hs hf).trans
    ((Nat.le_add_right _ 5).trans (le_WPr n))

/-- The setup's operation count. -/
def Sset (n : ℕ) : ℕ := 72 * n + 60 + (SL n + 3)

theorem setup_run {n d : ℕ} (v : RegNode n) (u : Fin n) (hd : d ≤ n) :
    LS.Run setup (Fin.append (cr 0 0 0 0 0 0 0) (stP (propB n d (encE v.E) (encA v.A) u 0) 0 0 0 0))
      (Fin.append (cr 0 0 0 0 0 0 0)
        (stP (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) 0 (v.resDeg d u) 0 1)) (Sset n) (WPr n) := by
  have hk := resDeg_le_n v u hd
  have hL := cands_card_le (d := d) v u
  have r1 := rdLS_run v u hd
  rw [Pin_eq, append_update_PR, stP_upd6] at r1
  have r2 := Lwrap_run v u hd hk
  have r3 := LS.Run.assign (PR 8) (.const 1) (msz_body v u hd hL (Nat.zero_le _) hk Nat.one_le_two_pow
    (Nat.zero_le 1))
  rw [show (RM.LE.const 1 : RM.LE (7 + 64)).eval _ = 1 from rfl, append_update_PR, stP_upd8] at r3
  exact (r1.mono le_rfl (le_max_left _ _)).seq ((r2.mono le_rfl (le_max_right _ _)).seq r3)

/-- The pre-loop block's operation count. -/
def Spre (n : ℕ) : ℕ := 9 + Sset n

theorem pre_run {n d : ℕ} (v : RegNode n) (u : Fin n) (hd : d ≤ n) {x : ℕ} (hx : x ≤ 1) :
    LS.Run pre (Fin.append (cr 0 0 0 0 0 0 0) (bQ (propB n d (encE v.E) (encA v.A) u 0) x))
      (cbE (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) ((v.cands d u).sort (· ≤ ·)).length encE
        ((v.cands d u).sort (· ≤ ·), v.resDeg d u, ∅)) (Spre n) (WPr n) := by
  have h0 := msz_body v u hd (L := 0) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) Nat.one_le_two_pow
    (Nat.zero_le 1) (t := 0) (k := 0) (s := 0) (f := 0)
  rw [stP_propB0] at h0
  have r1 := clr_run (propB n d (encE v.E) (encA v.A) u 0) (propB_high _ _ _ _ _ _ (by decide))
    (propB_high _ _ _ _ _ _ (by decide)) (propB_high _ _ _ _ _ _ (by decide)) h0
    ((show 5 ≤ n * n + n + 5 by omega).trans (le_WPr n)) hx
  have r2 := setup_run v u hd
  rw [stP_propB0] at r2
  refine (r1.seq r2).congr_out ?_
  simp [cbE, encE]

/-- The cleanup's operation count. -/
theorem fin_run {n d : ℕ} (v : RegNode n) (u : Fin n) (hd : d ≤ n) {k : ℕ} (hk : k ≤ n) (S : Finset (Fin n)) :
    LS.Run fin (cbOut (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) ((v.cands d u).sort (· ≤ ·)).length
        k encE S) (Pout n d (encE v.E) (encA v.A) u S) 9 (WPr n) := by
  have hL := cands_card_le (d := d) v u
  have hl : ((v.cands d u).sort (· ≤ ·)).length ≤ n := by rw [Finset.length_sort]; exact hL
  have hW0 := msz_body v u hd hL hl (Nat.sub_le k S.card |>.trans hk) (encE_lt S) (Nat.zero_le 1)
  have r1 := LS.Run.assign (PR 5) (.const 0) hW0
  have hW1 := msz_update_le' hW0 (PR 5) (x := 0) (by simp)
  have r2 := LS.Run.assign (PR 6) (.const 0) hW1
  have hW2 := msz_update_le' hW1 (PR 6) (x := 0) (by simp)
  have r3 := LS.Run.assign (PR 9) (.const 0) hW2
  refine (r1.seq (r2.seq r3)).congr_out ?_
  simp only [RM.LE.eval, cbOut]
  rw [append_update_PR, append_update_PR, append_update_PR, stP_upd5, stP_upd6, stP_upd9, propB_upd9, Pout,
    ← stP_propB0 n d (encE v.E) (encA v.A) u 0, stP_upd7, stP_propB0]

/-! ### Implementations -/

/-- **An implementation followed by a deterministic block.** -/
theorem Impl.then_det {a : ℕ} {β : Type} {e : ℕ} {P : Rand (Fin a → ℕ)} {q : Rand β} {F F' : β → Fin a → ℕ}
    {K : ℝ≥0∞} (h : Impl P q F K e) (s : LS a) {S W C : ℕ} (hrun : ∀ b, q.dist b ≠ 0 → LS.Run s (F b) (F' b) S W)
    (hσ : ∀ b, q.dist b ≠ 0 → msz (F b) ≤ W) (hc : s.mc ≤ C) (k b₀ : ℕ) :
    Impl (Rand.bind P fun σ => (RS.det s).den k b₀ σ) q F' (K + (detK k b₀ S W C s.nnm : ℝ≥0∞)) e := by
  have h1 := Impl.bind h (k₂ := fun b => Rand.pure b)
    (fun b hb => Impl.det_run (e := e) (hrun b hb) C hc (hσ b hb) k b₀ (x := b) (F := F') rfl)
  refine Impl.congr_law h1 (fun y => dist_eq_of_tsum (fun G => by rw [tsum_bind]; simp_rw [tsum_rpure]) y) ?_
  exact (cost_bind_pure q (fun b => b) e).le

/-- A bound on the constants' bit widths in the proposal's deterministic blocks. -/
def Cpre : ℕ := max 5 (max Comp.rdL.mc (max 3 (max KxA.mc HL.parseP.cmx)))

theorem pre_mc : pre.mc ≤ Cpre := by
  have h1 : rdLS.mc = Comp.rdL.mc := HL.ls_mc_rename fR _
  have h2 : Lwrap.mc ≤ max 3 (max KxA.mc HL.parseP.cmx) := HL.hlWrap_mc _ _ _ _ _ _ _ _
  simp only [pre, clr, setup, LS.mc, RM.LE.mc, Nat.size_zero, Nat.size_one]
  unfold Cpre
  omega

theorem fin_mc : fin.mc ≤ Cpre := by
  simp only [fin, LS.mc, RM.LE.mc, Nat.size_zero]; unfold Cpre; omega

theorem bset_mc : bset.mc ≤ Cpre := by
  simp only [bset, LS.mc, RM.LE.mc, show Nat.size 19 = 5 by decide, show Nat.size 20 = 5 by decide]
  unfold Cpre; omega

/-- The weighted branch. -/
def brW (c₀ : ℕ) : RS (7 + 64) := .seq (.det pre) (cbLoopRS (apxC c₀) addLS)

/-- The uniform branch. -/
def brU : RS (7 + 64) := .seq (.det pre) (cbLoopRS apxU addLS)

/-- The branch on the mixing coin. -/
def mixRS (c₀ : ℕ) : RS (7 + 64) := .ite (.var (PR 16)) (brW c₀) brU

/-- **The proposal machine.** -/
def propRS (c₀ : ℕ) : RS (7 + 64) :=
  .seq (.det bset) (.seq (bernRS.rename fB) (.seq (mixRS c₀) (.det fin)))

/-- The constant of `condBernoulli`'s cost bound. -/
noncomputable def KcbE (e : ℕ) : ℕ := Classical.choose (condBernoulli_cost_aux e)

def Kpre (kk b₀ n : ℕ) : ℕ := detK kk b₀ (Spre n) (WPr n) Cpre pre.nnm

def KbrW (kk b₀ c₀ n e : ℕ) : ℝ≥0∞ :=
  KcbLoop (KaC kk b₀ c₀ n : ℝ≥0∞) kk b₀ (WA n) (SA n) CA e addLS + (Kpre kk b₀ n : ℝ≥0∞)

def KbrU (kk b₀ n e : ℕ) : ℝ≥0∞ :=
  KcbLoop (KaU kk b₀ n : ℝ≥0∞) kk b₀ (WA n) (SA n) CA e addLS * (((KcbE e * (n + 1) * 2 ^ (e + 1) : ℕ) : ℝ≥0∞) + 1) +
    (Kpre kk b₀ n : ℝ≥0∞)

theorem msz_bQ0 {n d : ℕ} (v : RegNode n) (u : Fin n) (hd : d ≤ n) {x : ℕ} (hx : x ≤ 1) :
    msz (Fin.append (cr 0 0 0 0 0 0 0) (bQ (propB n d (encE v.E) (encA v.A) u 0) x)) ≤ WPr n := by
  have h0 := msz_body v u hd (L := 0) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) Nat.one_le_two_pow
    (Nat.zero_le 1) (t := 0) (k := 0) (s := 0) (f := 0)
  rw [stP_propB0] at h0
  exact msz_bQ h0 ((show 5 ≤ n * n + n + 5 by omega).trans (le_WPr n)) hx

theorem brW_impl {n d : ℕ} (v : RegNode n) (u : Fin n) (hn : 1 ≤ n) (hd : d ≤ n) {Cc : ℝ}
    (ht : IM.Tame Cc (resSeq d v)) (hm : 3 ≤ v.m) {c₀ : ℕ} (hC : Cc + 2 ≤ c₀) {kk b₀ c e : ℕ} (hc : 1 ≤ c)
    (he : 224 ≤ e) (hne : (v.cands d u).Nonempty) :
    Impl ((brW c₀).den kk b₀ (Fin.append (cr 0 0 0 0 0 0 0) (bQ (propB n d (encE v.E) (encA v.A) u 0) 1)))
      (condBernoulli ((v.cands d u).sort (· ≤ ·)) (weight d v) (v.resDeg d u) c)
      (cbOut (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) ((v.cands d u).sort (· ≤ ·)).length
        (v.resDeg d u) encE) (KbrW kk b₀ c₀ n e) e := by
  have hrun := pre_run v u hd (x := 1) le_rfl
  have hσ := msz_bQ0 v u hd (x := 1) le_rfl
  have hL := propCB_impl v u hn hd ht hm hC hc (by omega)
    (coinCost_holds kk b₀ c₀ n d (encE v.E) (encA v.A) u c e hc he) hne
  rw [← hrun.exec] at hL
  exact Impl.pt_bind (RS.det_point kk b₀ pre _) (RS.cost_det_run hrun Cpre pre_mc hσ kk b₀) hL

theorem brU_impl {n d : ℕ} (v : RegNode n) (u : Fin n) (hn : 1 ≤ n) (hd : d ≤ n) {kk b₀ e : ℕ} (he : 54 ≤ e)
    (hne : (v.cands d u).Nonempty) (hk : v.resDeg d u ≤ (v.cands d u).card) :
    Impl (brU.den kk b₀ (Fin.append (cr 0 0 0 0 0 0 0) (bQ (propB n d (encE v.E) (encA v.A) u 0) 0)))
      (uniform (v.nbhds d u))
      (cbOut (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) ((v.cands d u).sort (· ≤ ·)).length
        (v.resDeg d u) encE) (KbrU kk b₀ n e) e := by
  have hrun := pre_run v u hd (x := 0) (Nat.zero_le 1)
  have hσ := msz_bQ0 v u hd (x := 0) (Nat.zero_le 1)
  have hL := uniCB_impl v u hn hd (by omega) (uniCost_holds kk b₀ n e he) hne
  have hlen : ((v.cands d u).sort (· ≤ ·)).length ≤ n := by rw [Finset.length_sort]; exact cands_card_le v u
  have hL2 := Impl.trans_law hL (r := uniform (v.nbhds d u)) (K' := ((KcbE e * (n + 1) * 2 ^ (e + 1) : ℕ) : ℝ≥0∞))
    (fun S => by
      rw [condBernoulli_ones_dist _ (Finset.sort_nodup _ _) _ (by rw [Finset.length_sort]; exact hk) 1 S,
        Finset.sort_toFinset]; rfl)
    (by
      have h1 := Classical.choose_spec (condBernoulli_cost_aux e) ((v.cands d u).sort (· ≤ ·)) (fun _ => (1 : ℝ))
        (v.resDeg d u) 1
      refine h1.trans (le_trans ?_ (le_mul_of_one_le_right' le_add_self))
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  rw [← hrun.exec] at hL2
  exact Impl.pt_bind (RS.det_point kk b₀ pre _) (RS.cost_det_run hrun Cpre pre_mc hσ kk b₀) hL2

def Kmix (kk b₀ c₀ n e : ℕ) : ℝ≥0∞ :=
  KbrW kk b₀ c₀ n e + KbrU kk b₀ n e + (Kcond kk b₀ (RM.LE.var (PR 16)) (WPr n) : ℝ≥0∞)

theorem eval_bQ (σ : Fin 64 → ℕ) (x : ℕ) :
    (RM.LE.var (PR 16)).eval (Fin.append (cr 0 0 0 0 0 0 0) (bQ σ x)) = x := by
  rw [eval_PR]; simp [bQ]

theorem mix_impl {n d : ℕ} (v : RegNode n) (u : Fin n) (hn : 1 ≤ n) (hd : d ≤ n) {Cc : ℝ}
    (ht : IM.Tame Cc (resSeq d v)) (hm : 3 ≤ v.m) {c₀ : ℕ} (hC : Cc + 2 ≤ c₀) {kk b₀ c e : ℕ} (hc : 1 ≤ c)
    (he : 224 ≤ e) (hne : (v.cands d u).Nonempty) (hk : v.resDeg d u ≤ (v.cands d u).card) (b : Bool) :
    Impl ((mixRS c₀).den kk b₀
        (Fin.append (cr 0 0 0 0 0 0 0) (bQ (propB n d (encE v.E) (encA v.A) u 0) b.toNat)))
      (if b then condBernoulli ((v.cands d u).sort (· ≤ ·)) (weight d v) (v.resDeg d u) c
        else uniform (v.nbhds d u))
      (cbOut (propB n d (encE v.E) (encA v.A) u (v.cands d u).card) ((v.cands d u).sort (· ≤ ·)).length
        (v.resDeg d u) encE) (Kmix kk b₀ c₀ n e) e := by
  have hw := cond_cost_le kk b₀ (RM.LE.var (PR 16))
    (σ := Fin.append (cr 0 0 0 0 0 0 0) (bQ (propB n d (encE v.E) (encA v.A) u 0) b.toNat)) (W := WPr n)
    (by decide) (msz_bQ0 v u hd (by cases b <;> simp))
  cases b
  · have h1 := brU_impl v u hn hd (kk := kk) (b₀ := b₀) (e := e) (by omega) hne hk
    have h := Impl.ite_neg (c := RM.LE.var (PR 16)) (p := brW c₀) (q := brU)
      (K' := (Kcond kk b₀ (RM.LE.var (PR 16)) (WPr n) : ℝ≥0∞)) (by rw [eval_bQ]; try rfl) h1 (Nat.cast_le.2 hw)
    rw [if_neg Bool.false_ne_true]
    exact h.mono (by unfold Kmix; gcongr; exact le_add_self)
  · have h1 := brW_impl v u hn hd ht hm hC (kk := kk) (b₀ := b₀) (c := c) (e := e) hc he hne
    have h := Impl.ite_pos (c := RM.LE.var (PR 16)) (p := brW c₀) (q := brU)
      (K' := (Kcond kk b₀ (RM.LE.var (PR 16)) (WPr n) : ℝ≥0∞)) (by rw [eval_bQ]; decide) h1 (Nat.cast_le.2 hw)
    rw [if_pos rfl]
    exact h.mono (by unfold Kmix; gcongr; exact le_self_add)

def Kbern (kk b₀ n e : ℕ) : ℝ≥0∞ := 24 * (KR kk (max b₀ (WPr n)) : ℝ≥0∞) * (4 * ((6 : ℕ) : ℝ≥0∞) ^ e + 1)

/-- The proposal machine's constant. -/
def Kprop (kk b₀ c₀ n e : ℕ) : ℝ≥0∞ :=
  Kbern kk b₀ n e + (Kmix kk b₀ c₀ n e + (detK kk b₀ 9 (WPr n) Cpre fin.nnm : ℝ≥0∞)) +
    (detK kk b₀ 6 (WPr n) Cpre bset.nnm : ℝ≥0∞)

theorem bQ_fB (σ : Fin 64 → ℕ) (h : ∀ i : Fin 64, 13 ≤ (i : ℕ) → σ i = 0) :
    Fin.append (cr 0 0 0 0 0 0 0) (bQ σ 0) ∘ fB = bernIn 19 20 := by
  have h15 := h 15 (by decide)
  have h17 := h 17 (by decide)
  have h18 := h 18 (by decide)
  have h19 := h 19 (by decide)
  have h20 := h 20 (by decide)
  have h21 := h 21 (by decide)
  rw [comp_fB]
  funext i; fin_cases i <;> simp [gB, bQ, bernIn, Function.update_apply, *]

/-- **The proposal machine implements the proposal** at a node with a tame residual sequence, `m ≥ 3`, a nonempty
candidate set and `resDeg u ≤ |cands|`. -/
theorem propRS_impl {n d : ℕ} (v : RegNode n) (u : Fin n) (hn : 1 ≤ n) (hd : d ≤ n) {Cc : ℝ}
    (ht : IM.Tame Cc (resSeq d v)) (hm : 3 ≤ v.m) {c₀ : ℕ} (hC : Cc + 2 ≤ c₀) {kk b₀ e : ℕ}
    (he : 224 ≤ e) (hne : (v.cands d u).Nonempty) (hk : v.resDeg d u ≤ (v.cands d u).card) :
    Impl ((propRS c₀).den kk b₀ (Pin n d (encE v.E) (encA v.A) u)) (proposal d v u)
      (Pout n d (encE v.E) (encA v.A) u) (Kprop kk b₀ c₀ n e) e := by
  set σ₀ := propB n d (encE v.E) (encA v.A) u 0 with hσ₀
  have hPin : Pin n d (encE v.E) (encA v.A) u = Fin.append (cr 0 0 0 0 0 0 0) σ₀ := rfl
  have hW0 : msz (Fin.append (cr 0 0 0 0 0 0 0) σ₀) ≤ WPr n := by
    have h0 := msz_body v u hd (L := 0) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) Nat.one_le_two_pow
      (Nat.zero_le 1) (t := 0) (k := 0) (s := 0) (f := 0)
    rwa [stP_propB0] at h0
  have h5 : 5 ≤ WPr n := (show 5 ≤ n * n + n + 5 by omega).trans (le_WPr n)
  have hb := bset_run σ₀ (propB_high _ _ _ _ _ _ (by decide)) hW0 h5
  -- the mixing coin
  set τ := Fin.append (cr 0 0 0 0 0 0 0) (bQ σ₀ 0) with hτ
  have hτW : msz τ ≤ WPr n := msz_bQ0 v u hd (Nat.zero_le 1)
  have hτf : τ ∘ fB = bernIn 19 20 := bQ_fB σ₀ fun i hi => propB_high _ _ _ _ _ _ (by omega)
  have hc₁ : Nat.size 20 + 1 ≤ 6 * (bitSize (19 / 20 : ℚ) + 1) := by
    rw [show Nat.size 20 = 5 by decide]; omega
  have hbern := bernRS_bernoulli kk (max b₀ (mszOut fB τ)) 19 20 (19 / 20) (by norm_num) (by norm_num)
    (by norm_num) 6 hc₁ (e := e) (by omega)
  rw [← hτf] at hbern
  have hR := (Impl.rename fB_inj kk b₀ bernRS τ hbern).mono (K' := Kbern kk b₀ n e) (by
    unfold Kbern
    have := KR_mono (k := kk) (max_le_max le_rfl ((mszOut_le fB τ).trans hτW) : max b₀ (mszOut fB τ) ≤ max b₀ (WPr n))
    gcongr)
  have hout : ∀ x : Bool, merge fB τ (bernOut 19 20 x) = Fin.append (cr 0 0 0 0 0 0 0) (bQ σ₀ x.toNat) := by
    intro x
    have e1 : bernOut 19 20 x = Function.update (τ ∘ fB) 3 x.toNat := by
      rw [hτf]; funext i; fin_cases i <;> rfl
    rw [e1, merge_update fB_inj, show fB 3 = PR 16 from rfl, hτ, append_update_PR]
    unfold bQ; rw [Function.update_idem]
  have hL : ((v.cands d u).sort (· ≤ ·)).length ≤ n := by rw [Finset.length_sort]; exact cands_card_le v u
  have hrest := Impl.bind hR (k₁ := (RS.seq (mixRS c₀) (.det fin)).den kk b₀)
    (k₂ := fun b => if b then condBernoulli ((v.cands d u).sort (· ≤ ·)) (weight d v) (v.resDeg d u) (formulaWork v)
      else uniform (v.nbhds d u))
    (G' := Pout n d (encE v.E) (encA v.A) u) (fun b _ => by
      rw [hout b]
      exact Impl.then_det (mix_impl v u hn hd ht hm hC (kk := kk) (b₀ := b₀) (Nat.one_le_pow _ _ (by omega)) he
        hne hk b) fin (fun S _ => fin_run v u hd (resDeg_le_n v u hd) S)
        (fun S _ => msz_body v u hd (cands_card_le v u) hL ((Nat.sub_le _ _).trans (resDeg_le_n v u hd))
          (encE_lt S) (Nat.zero_le 1)) fin_mc kk b₀)
  rw [← hb.exec] at hrest
  exact Impl.pt_bind (RS.det_point kk b₀ bset _) (RS.cost_det_run hb Cpre bset_mc hW0 kk b₀) hrest

end

end FullParams

end RegularSampling
