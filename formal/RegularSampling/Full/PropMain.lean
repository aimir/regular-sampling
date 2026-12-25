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
  obtain ⟨hrun, hpost⟩ := HL.hlWrap_run (O := 2 ^ κA n) (L := n + 1) (fun i => PR (eσ i)) emb_inj inpL (PR 10) KxA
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
def fB : Fin 9 → Fin (7 + 64) := ![PR 13, PR 14, PR 15, PR 16, PR 17, PR 18, PR 19, PR 20, PR 21]

theorem fB_inj : Function.Injective fB := by decide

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
def WP (n : ℕ) : ℕ := max (4 * (n * n + n + 1) + 6) (WA n)

theorem le_WP (n : ℕ) : n * n + n + 5 ≤ WP n := le_max_of_le_left (by nlinarith)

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

end

end FullParams

end RegularSampling
