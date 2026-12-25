/-
  M5, formula nodes: the formula part's output (`OutSpec`).

  After the SAR-BF step, if a neighbourhood `S` was accepted (flag `1`), the exposure programs write the child's
  decided entries and exposed set into the top registers (`HL.xP`, `HL.xEP`); otherwise the attempt's rejection is
  written. Then the type register, the flag and the proposal's registers are cleared.
-/
import RegularSampling.Full.FormLeaf
import RegularSampling.Machine.RM.HLExpose

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### Registers of the formula part -/

section Regs

variable (X : ℕ)

/-- The head registers. -/
abbrev hdF (i : Fin 15) : Fin (NF X) := Fin.castAdd (NY X) i

/-- The SAR-BF step's flag. -/
def flF : Fin (NF X) := Fin.natAdd 15 (Fin.castAdd (ABr X) (vP 3))

/-- The proposal's registers. -/
def prF (i : Fin 64) : Fin (NF X) :=
  Fin.natAdd 15 (Fin.natAdd (22 + RM.Comp.PR) (Fin.castAdd (2 + X) (PR i)))

/-- The scratch registers. -/
def scF (x : Fin X) : Fin (NF X) :=
  Fin.natAdd 15 (Fin.natAdd (22 + RM.Comp.PR) (Fin.natAdd 71 (Fin.natAdd 2 x)))

theorem scF_val (x : Fin X) : (scF X x).val = 132 + x.val := by
  simp [scF, RM.Comp.PR]; omega

theorem hdF_val (i : Fin 15) : (hdF X i).val = i.val := by simp [hdF]

theorem prF_val (i : Fin 64) : (prF X i).val = 66 + i.val := by
  simp [prF, PR, RM.Comp.PR]; omega

theorem flF_val : (flF X).val = 40 := by
  simp [flF, vP, RM.Comp.PR]

end Regs

/-! ### The program -/

section Prog

variable (X : ℕ) (hX : 32 ≤ X)

def embA (i : Fin (24 + 1 + 5)) : Fin (NF X) := scF X (Fin.castLE (by omega) i)

def embE (i : Fin (8 + 1 + 5)) : Fin (NF X) := scF X (Fin.castLE (by omega) i)

def rTF : Fin (NF X) := scF X ⟨30, by omega⟩

/-- The exposure program's inputs: `n, u, E, A, S`. -/
def inpXA : Fin 24 → Option (Fin (NF X)) := fun x =>
  if x = 0 then some (hdF X 0) else if x = 1 then some (prF X 4) else if x = 2 then some (hdF X 2)
  else if x = 3 then some (hdF X 3) else if x = 4 then some (prF X 7) else none

/-- The exposed set's inputs: `u, E`. -/
def inpXE : Fin 8 → Option (Fin (NF X)) := fun x =>
  if x = 0 then some (prF X 4) else if x = 1 then some (hdF X 2) else none

/-- `κ = n² + 1`. -/
def KA : RM.LE (NF X) := .bin .add (.bin .mul (.var (hdF X 0)) (.var (hdF X 0))) (.const 1)

/-- `κ = n + 2`. -/
def KE : RM.LE (NF X) := .bin .add (.var (hdF X 0)) (.const 2)

/-- The child's decided entries into the top register `A`. -/
def wA : LS (NF X) := HL.hlWrap (embA X hX) (inpXA X) (rTF X hX) (KA X) HL.xP 6 (hdF X 3) (hdF X 8)

/-- The child's exposed set into the top register `E`. -/
def wE : LS (NF X) := HL.hlWrap (embE X hX) (inpXE X) (rTF X hX) (KE X) HL.xEP 5 (hdF X 2) (hdF X 9)

/-- The rejection: `E, A, r := 0`. -/
def rejL : LS (NF X) :=
  .seq (.assign (hdF X 2) (.const 0)) (.seq (.assign (hdF X 3) (.const 0)) (.assign (hdF X 5) (.const 0)))

/-- Clearing the type register, the flag and the proposal's registers. -/
def clrL : LS (NF X) :=
  .seq (.assign (hdF X 14) (.const 0)) (.seq (.assign (flF X) (.const 0)) (.seq (.assign (prF X 0) (.const 0))
    (.seq (.assign (prF X 1) (.const 0)) (.seq (.assign (prF X 2) (.const 0)) (.seq (.assign (prF X 3) (.const 0))
      (.seq (.assign (prF X 4) (.const 0)) (.assign (prF X 7) (.const 0))))))))

/-- **The formula part's output.** -/
def fOutL : LS (NF X) := .seq (.ite (.var (flF X)) (.seq (wA X hX) (wE X hX)) (rejL X)) (clrL X)

end Prog

/-! ### Clearing the step region -/

theorem hw_zero : hw 0 0 0 0 0 0 0 0 0 0 0 0 0 = 0 := by funext j; fin_cases j <;> rfl
theorem p4_zero : p4 0 0 0 0 = 0 := by funext j; fin_cases j <;> rfl
theorem q11_zero : q11 0 0 0 0 = 0 := by funext j; fin_cases j <;> rfl
theorem g3_zero : g3 0 0 = 0 := by funext j; fin_cases j <;> rfl
theorem cr_zero : cr 0 0 0 0 0 0 0 = 0 := by funext j; fin_cases j <;> rfl

theorem append_zero' {m k : ℕ} : (Fin.append (0 : Fin m → ℕ) (0 : Fin k → ℕ)) = 0 := by
  funext j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

theorem hzero_clear (f : ℕ) : Function.update (hzero f) (vP 3) 0 = 0 := by
  unfold hzero reg vP
  rw [update_append_natAdd, update_append_castAdd]
  have : Function.update (p4 0 0 0 f) 3 0 = 0 := by funext j; fin_cases j <;> rfl
  rw [this, hw_zero, q11_zero, g3_zero, p4_zero, append_zero', append_zero', append_zero', append_zero']

theorem propB_clear0 (n d E A u : ℕ) :
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (propB n d E A u 0) 0 0) 1 0) 2 0) 3 0) 4 0) 7 0 = 0 := by
  funext i
  simp only [Function.update_apply, propB, Pi.zero_apply]
  split_ifs <;> rfl

theorem propB_clear (n d E A u : ℕ) (x : ℕ) :
    Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (propB n d E A u 0) 7 x) 0 0) 1 0) 2 0) 3 0) 4 0) 7 0 = 0 := by
  funext i
  simp only [Function.update_apply, propB, Pi.zero_apply]
  split_ifs <;> rfl

/-! ### Runs -/

theorem run_zero {a : ℕ} (i : Fin a) (σ : Fin a → ℕ) {W : ℕ} (hW : msz σ ≤ W) :
    LS.Run (.assign i (.const 0)) σ (Function.update σ i 0) 3 W :=
  LS.Run.assign i (.const 0) hW

theorem msz_upd0 {a : ℕ} (σ : Fin a → ℕ) (i : Fin a) {W : ℕ} (hW : msz σ ≤ W) : msz (Function.update σ i 0) ≤ W :=
  (RM.msz_update_le σ i 0).trans (max_le hW (by simp))

theorem clrL_run (X : ℕ) (σ : Fin (NF X) → ℕ) {W : ℕ} (hW : msz σ ≤ W) :
    LS.Run (clrL X) σ (Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update σ (hdF X 14) 0) (flF X) 0) (prF X 0) 0) (prF X 1) 0)
      (prF X 2) 0) (prF X 3) 0) (prF X 4) 0) (prF X 7) 0) 24 W := by
  have h1 := msz_upd0 σ (hdF X 14) hW
  have h2 := msz_upd0 _ (flF X) h1
  have h3 := msz_upd0 _ (prF X 0) h2
  have h4 := msz_upd0 _ (prF X 1) h3
  have h5 := msz_upd0 _ (prF X 2) h4
  have h6 := msz_upd0 _ (prF X 3) h5
  have h7 := msz_upd0 _ (prF X 4) h6
  exact (run_zero _ _ hW).seq ((run_zero _ _ h1).seq ((run_zero _ _ h2).seq ((run_zero _ _ h3).seq
    ((run_zero _ _ h4).seq ((run_zero _ _ h5).seq ((run_zero _ _ h6).seq (run_zero _ _ h7)))))))

theorem rejL_run (X : ℕ) (σ : Fin (NF X) → ℕ) {W : ℕ} (hW : msz σ ≤ W) :
    LS.Run (rejL X) σ (Function.update (Function.update (Function.update σ (hdF X 2) 0) (hdF X 3) 0) (hdF X 5) 0)
      9 W := by
  have h1 := msz_upd0 σ (hdF X 2) hW
  have h2 := msz_upd0 _ (hdF X 3) h1
  exact (run_zero _ _ hW).seq ((run_zero _ _ h1).seq (run_zero _ _ h2))

/-- The formula part's state after the SAR-BF step. -/
def stO (Θ : FullParams) (X : ℕ) {n : ℕ} (d c : ℕ) (v : RegNode n) (u : Fin n) (o : Option (Finset (Fin n))) :
    Fin (NF X) → ℕ :=
  Fin.append (fH Θ n d c v) (sbOut (Fin.append (Pin n d (encE v.E) (encA v.A) u) 0) (riF X) (encE (n := n)) o)

theorem stO_none (Θ : FullParams) (X : ℕ) {n : ℕ} (d c : ℕ) (v : RegNode n) (u : Fin n) :
    stO Θ X d c v u none = Fin.append (fH Θ n d c v)
      (Fin.append (hzero 0) (Fin.append (Pin n d (encE v.E) (encA v.A) u) (0 : Fin (2 + X) → ℕ))) := rfl

theorem stO_some (Θ : FullParams) (X : ℕ) {n : ℕ} (d c : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) :
    stO Θ X d c v u (some S) = Fin.append (fH Θ n d c v)
      (Fin.append (hzero 1) (Fin.append (Pout n d (encE v.E) (encA v.A) u S) (0 : Fin (2 + X) → ℕ))) := by
  show Fin.append _ (Fin.append (hzero 1) _) = _
  rw [upd_riF]

theorem fOut_none (Θ : FullParams) (X : ℕ) (hX : 32 ≤ X) {n : ℕ} (d c : ℕ) (v : RegNode n) (u : Fin n) {W : ℕ}
    (hW : msz (stO Θ X d c v u none) ≤ W) :
    LS.Run (fOutL X hX) (stO Θ X d c v u none) (Fin.append (fOutH d c v u none) 0) (4 + 1 + 9 + 24) W := by
  have hf : (RM.LE.var (flF X)).eval (stO Θ X d c v u none) = 0 := by
    rw [stO_none]; show Fin.append _ _ (flF X) = 0; unfold flF; simp [hzero]
  have r1 := LS.Run.ite_neg (s := .seq (wA X hX) (wE X hX)) hf (rejL_run X _ hW) hW
  have r2 := clrL_run X _ (msz_upd0 _ (hdF X 5) (msz_upd0 _ (hdF X 3) (msz_upd0 _ (hdF X 2) hW)))
  refine (r1.seq r2).congr_out ?_
  rw [stO_none]
  simp only [flF, prF, PR, update_append_castAdd, update_append_natAdd, hzero_clear]
  congr 1
  · funext i; fin_cases i <;> rfl
  · unfold Pin
    simp only [update_append_natAdd, propB_clear0, cr_zero, append_zero']

/-! ### The exposure wrappers -/

theorem scF_inj (X : ℕ) : Function.Injective (scF X) := fun x y h => by
  have := congrArg Fin.val h; rw [scF_val, scF_val] at this; exact Fin.ext (by omega)

theorem ne_of_val {N : ℕ} {i j : Fin N} (h : i.val ≠ j.val) : i ≠ j := fun e => h (congrArg Fin.val e)

/-- **The decided entries' wrapper.** -/
theorem wA_run (X : ℕ) (hX : 32 ≤ X) (τ : Fin (NF X) → ℕ) {n u E A S : ℕ} (hn : 0 < n) (hu : u < n)
    (hE : E < 2 ^ n) (hS : S < 2 ^ n) (hA : A < 2 ^ (n * n))
    (h0 : τ (hdF X 0) = n) (h4 : τ (prF X 4) = u) (h2 : τ (hdF X 2) = E) (h3 : τ (hdF X 3) = A)
    (h7 : τ (prF X 7) = S) (hz : ∀ x : Fin X, τ (scF X x) = 0) :
    LS.Run (wA X hX) τ (Function.update (Function.update τ (hdF X 3) (HL.xA n u E A S)) (hdF X 8) 0)
      (7 + 12 * (n * n + 1) + HL.xS n n + 9 * (24 + 1 + 5) + 40) (max (msz τ) ((n * n + 1 + 2) * (n + 1) + 1)) := by
  have hemb : Function.Injective (embA X hX) := (scF_inj X).comp (Fin.castLE_injective _)
  have vE : ∀ i, (embA X hX i).val = 132 + i.val := fun i => by simp [embA, scF_val]
  have vT : (rTF X hX).val = 162 := by simp [rTF, scF_val]
  have eh : ∀ i (k : Fin 15), embA X hX i ≠ hdF X k := fun i k =>
    ne_of_val (by rw [vE, hdF_val]; have := k.isLt; omega)
  have ep : ∀ i (k : Fin 64), embA X hX i ≠ prF X k := fun i k =>
    ne_of_val (by rw [vE, prF_val]; have := k.isLt; have := i.isLt; omega)
  have th : ∀ k : Fin 15, rTF X hX ≠ hdF X k := fun k => ne_of_val (by rw [vT, hdF_val]; have := k.isLt; omega)
  have tp : ∀ k : Fin 64, rTF X hX ≠ prF X k := fun k => ne_of_val (by rw [vT, prF_val]; have := k.isLt; omega)
  have hT : ∀ i, embA X hX i ≠ rTF X hX := fun i => ne_of_val (by rw [vE, vT]; have := i.isLt; omega)
  have hon' : hdF X 3 ≠ hdF X 8 := ne_of_val (by rw [hdF_val, hdF_val]; decide)
  have hinp : ∀ x r, inpXA X x = some r → (∀ i, embA X hX i ≠ r) ∧ r ≠ rTF X hX := by
    intro x r hx
    unfold inpXA at hx
    split_ifs at hx <;> (obtain rfl := Option.some.inj hx) <;>
      first | exact ⟨fun i => eh i _, (th _).symm⟩ | exact ⟨fun i => ep i _, (tp _).symm⟩
  have hK : (KA X).eval (Function.update τ (rTF X hX) 1) = n * n + 1 := by
    have hne : hdF X 0 ≠ rTF X hX := (th 0).symm
    simp [KA, RM.LE.eval, BOp.f, Function.update_of_ne hne, h0]
  have hsrc : ∀ x : Fin 24, (HL.initSt (b := 1) (inpXA X) τ).s x =
      if x = 0 then (n : ℤ) else if x = 1 then (u : ℤ) else if x = 2 then (E : ℤ) else if x = 3 then (A : ℤ)
      else if x = 4 then (S : ℤ) else 0 := by
    intro x
    simp only [HL.initSt, HL.srcV, inpXA]
    split_ifs <;> simp [h0, h4, h2, h3, h7]
  have p1 : n < 2 ^ (n * n + 1) := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by nlinarith))
  have p2 : 2 ^ n < 2 ^ (n * n + 1) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
  have p3 : 2 ^ (n * n) < 2 ^ (n * n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hg : HL.Good (2 ^ (n * n + 1)) n (HL.initSt (b := 1) (inpXA X) τ) := by
    refine ⟨fun x => ?_, fun _ _ => by simp [HL.initSt], fun _ _ _ => by simp [HL.initSt]⟩
    rw [hsrc]
    split_ifs <;> simp <;> norm_cast <;> omega
  have hpre : HL.XIn n u E A S (HL.initSt (b := 1) (inpXA X) τ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hsrc] <;> simp
  obtain ⟨hrun, hpost⟩ := HL.hlWrap_run (O := 2 ^ (n * n + 1)) (L := n) (embA X hX) hemb (inpXA X) (rTF X hX)
    (KA X) HL.xP 6 (hdF X 3) (hdF X 8) hT (fun i => eh i 3) (fun i => eh i 8) (th 3) (th 8) hon' hinp τ
    (fun i => hz _) (hz _) hK rfl
    (HL.xP_HT hn le_rfl le_rfl hE hS hA hu) hg hpre
  rw [hpost] at hrun
  simp only [Int.toNat_natCast, Int.toNat_neg_natCast] at hrun
  rw [size_VB_pow] at hrun
  exact hrun.mono (by simp [KA, RM.LE.steps]) le_rfl

/-- **The exposed set's wrapper.** -/
theorem wE_run (X : ℕ) (hX : 32 ≤ X) (τ : Fin (NF X) → ℕ) {n u E : ℕ} (hu : u < n) (hE : E < 2 ^ n)
    (h0 : τ (hdF X 0) = n) (h4 : τ (prF X 4) = u) (h2 : τ (hdF X 2) = E) (hz : ∀ x : Fin X, τ (scF X x) = 0) :
    LS.Run (wE X hX) τ (Function.update (Function.update τ (hdF X 2) (HL.xE u E)) (hdF X 9) 0)
      (4 + 12 * (n + 2) + (600 + u * 92) + 9 * (8 + 1 + 5) + 40) (max (msz τ) ((n + 2 + 2) * (1 + 1) + 1)) := by
  have hemb : Function.Injective (embE X hX) := (scF_inj X).comp (Fin.castLE_injective _)
  have vE : ∀ i, (embE X hX i).val = 132 + i.val := fun i => by simp [embE, scF_val]
  have vT : (rTF X hX).val = 162 := by simp [rTF, scF_val]
  have eh : ∀ i (k : Fin 15), embE X hX i ≠ hdF X k := fun i k =>
    ne_of_val (by rw [vE, hdF_val]; have := k.isLt; omega)
  have ep : ∀ i (k : Fin 64), embE X hX i ≠ prF X k := fun i k =>
    ne_of_val (by rw [vE, prF_val]; have := k.isLt; have := i.isLt; omega)
  have th : ∀ k : Fin 15, rTF X hX ≠ hdF X k := fun k => ne_of_val (by rw [vT, hdF_val]; have := k.isLt; omega)
  have tp : ∀ k : Fin 64, rTF X hX ≠ prF X k := fun k => ne_of_val (by rw [vT, prF_val]; have := k.isLt; omega)
  have hT : ∀ i, embE X hX i ≠ rTF X hX := fun i => ne_of_val (by rw [vE, vT]; have := i.isLt; omega)
  have hon' : hdF X 2 ≠ hdF X 9 := ne_of_val (by rw [hdF_val, hdF_val]; decide)
  have hinp : ∀ x r, inpXE X x = some r → (∀ i, embE X hX i ≠ r) ∧ r ≠ rTF X hX := by
    intro x r hx
    unfold inpXE at hx
    split_ifs at hx <;> (obtain rfl := Option.some.inj hx) <;>
      first | exact ⟨fun i => eh i _, (th _).symm⟩ | exact ⟨fun i => ep i _, (tp _).symm⟩
  have hK : (KE X).eval (Function.update τ (rTF X hX) 1) = n + 2 := by
    simp [KE, RM.LE.eval, BOp.f, Function.update_of_ne (th 0).symm, h0]
  have hsrc : ∀ x : Fin 8, (HL.initSt (b := 1) (inpXE X) τ).s x =
      if x = 0 then (u : ℤ) else if x = 1 then (E : ℤ) else 0 := by
    intro x
    simp only [HL.initSt, HL.srcV, inpXE]
    split_ifs <;> simp [h4, h2]
  have p1 : u < 2 ^ (n + 2) := hu.trans (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have p2 : 2 ^ n < 2 ^ (n + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hg : HL.Good (2 ^ (n + 2)) 1 (HL.initSt (b := 1) (inpXE X) τ) := by
    refine ⟨fun x => ?_, fun _ _ => by simp [HL.initSt], fun _ _ _ => by simp [HL.initSt]⟩
    rw [hsrc]
    split_ifs <;> simp <;> norm_cast <;> omega
  have hpre : (HL.initSt (b := 1) (inpXE X) τ).s 0 = u ∧ (HL.initSt (b := 1) (inpXE X) τ).s 1 = E := by
    refine ⟨?_, ?_⟩ <;> rw [hsrc] <;> simp
  obtain ⟨hrun, hpost⟩ := HL.hlWrap_run (O := 2 ^ (n + 2)) (L := 1) (embE X hX) hemb (inpXE X) (rTF X hX)
    (KE X) HL.xEP 5 (hdF X 2) (hdF X 9) hT (fun i => eh i 2) (fun i => eh i 9) (th 2) (th 9) hon' hinp τ
    (fun i => hz _) (hz _) hK rfl (HL.xEP_HT le_rfl hE hu) hg hpre
  rw [hpost] at hrun
  simp only [Int.toNat_natCast, Int.toNat_neg_natCast] at hrun
  rw [size_VB_pow] at hrun
  exact hrun.mono (by simp [KE, RM.LE.steps]) le_rfl

/-- The output's operation count. -/
def Sout (n : ℕ) : ℕ :=
  1 + 4 + ((7 + 12 * (n * n + 1) + HL.xS n n + 9 * (24 + 1 + 5) + 40) +
    (4 + 12 * (n + 2) + (600 + n * 92) + 9 * (8 + 1 + 5) + 40)) + 24

theorem fOut_some (Θ : FullParams) (X : ℕ) (hX : 32 ≤ X) {n : ℕ} (d c : ℕ) (v : RegNode n) (u : Fin n)
    (S : Finset (Fin n)) {W : ℕ} (hW : msz (stO Θ X d c v u (some S)) ≤ W)
    (hW1 : (n * n + 1 + 2) * (n + 1) + 1 ≤ W) (hW2 : (n + 2 + 2) * (1 + 1) + 1 ≤ W) (hW3 : n * n + 3 ≤ W) :
    LS.Run (fOutL X hX) (stO Θ X d c v u (some S)) (Fin.append (fOutH d c v u (some S)) 0) (Sout n) W := by
  have hn : 0 < n := u.pos
  set τ0 := stO Θ X d c v u (some S) with hτ0
  have hE := encE_lt v.E
  have hA := encA_lt v.A
  have hS := encE_lt S
  have v0 : τ0 (hdF X 0) = n := by rw [hτ0, stO_some]; simp only [Fin.append_left]; rfl
  have v2 : τ0 (hdF X 2) = encE v.E := by rw [hτ0, stO_some]; simp only [Fin.append_left]; rfl
  have v3 : τ0 (hdF X 3) = encA v.A := by rw [hτ0, stO_some]; simp only [Fin.append_left]; rfl
  have v4 : τ0 (prF X 4) = u := by
    rw [hτ0, stO_some]; simp only [prF, PR, Fin.append_right, Fin.append_left, Pout]; rfl
  have v7 : τ0 (prF X 7) = encE S := by
    rw [hτ0, stO_some]; simp only [prF, PR, Fin.append_right, Fin.append_left, Pout]; rfl
  have vz : ∀ x, τ0 (scF X x) = 0 := fun x => by rw [hτ0, stO_some]; simp [scF]
  have vf : τ0 (flF X) = 1 := by rw [hτ0, stO_some]; simp [flF, hzero]
  have rA := wA_run X hX τ0 hn u.2 hE hS hA v0 v4 v2 v3 v7 vz
  set τ1 := Function.update (Function.update τ0 (hdF X 3) (HL.xA n u (encE v.E) (encA v.A) (encE S))) (hdF X 8) 0
    with hτ1
  have dh : ∀ i j : Fin 15, i.val ≠ j.val → hdF X i ≠ hdF X j := fun i j h => ne_of_val (by rw [hdF_val, hdF_val]; exact h)
  have dp : ∀ (i : Fin 64) (j : Fin 15), prF X i ≠ hdF X j := fun i j =>
    ne_of_val (by rw [prF_val, hdF_val]; have := j.isLt; omega)
  have ds : ∀ (x : Fin X) (j : Fin 15), scF X x ≠ hdF X j := fun x j =>
    ne_of_val (by rw [scF_val, hdF_val]; have := j.isLt; omega)
  have u0 : τ1 (hdF X 0) = n := by
    rw [hτ1, Function.update_of_ne (dh 0 8 (by decide)), Function.update_of_ne (dh 0 3 (by decide)), v0]
  have u2 : τ1 (hdF X 2) = encE v.E := by
    rw [hτ1, Function.update_of_ne (dh 2 8 (by decide)), Function.update_of_ne (dh 2 3 (by decide)), v2]
  have u4 : τ1 (prF X 4) = u := by
    rw [hτ1, Function.update_of_ne (dp 4 8), Function.update_of_ne (dp 4 3), v4]
  have uz : ∀ x, τ1 (scF X x) = 0 := fun x => by
    rw [hτ1, Function.update_of_ne (ds x 8), Function.update_of_ne (ds x 3), vz]
  have rE := wE_run X hX τ1 u.2 hE u0 u4 u2 uz
  have hxA : HL.xA n u (encE v.E) (encA v.A) (encE S) < 2 ^ (n * n) := HL.xPart_lt _ _ _ _ _ (n * n)
  have hxE : HL.xE u (encE v.E) < 2 ^ (n + 1) := by
    have : 2 ^ (u : ℕ) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) u.2
    unfold HL.xE; rw [pow_succ]; split_ifs <;> omega
  have sA : Nat.size (HL.xA n u (encE v.E) (encA v.A) (encE S)) ≤ W := (Nat.size_le.2 hxA).trans (by omega)
  have sE : Nat.size (HL.xE u (encE v.E)) ≤ W := (Nat.size_le.2 hxE).trans (by nlinarith)
  have hW1' : msz τ1 ≤ W :=
    msz_upd0 _ _ ((RM.msz_update_le _ _ _).trans (max_le hW sA))
  set τ2 := Function.update (Function.update τ1 (hdF X 2) (HL.xE u (encE v.E))) (hdF X 9) 0 with hτ2
  have hW2' : msz τ2 ≤ W :=
    msz_upd0 _ _ ((RM.msz_update_le _ _ _).trans (max_le hW1' sE))
  have rA' := rA.mono le_rfl (max_le hW hW1)
  have rE' := rE.mono le_rfl (max_le hW1' hW2)
  have hf : (RM.LE.var (flF X)).eval τ0 ≠ 0 := by show τ0 (flF X) ≠ 0; rw [vf]; omega
  have r1 := LS.Run.ite_pos (t := rejL X) hf (rA'.seq rE') hW
  have r2 := clrL_run X τ2 hW2'
  refine ((r1.seq r2).mono ?_ le_rfl).congr_out ?_
  · unfold Sout
    have : (u : ℕ) * 92 ≤ n * 92 := Nat.mul_le_mul_right _ u.2.le
    simp only [RM.LE.steps]
    omega
  · rw [hτ2, hτ1, hτ0, stO_some, HL.xA_eq, HL.xE_eq]
    simp only [flF, prF, PR, update_append_castAdd, update_append_natAdd, hzero_clear]
    congr 1
    · funext i; fin_cases i <;> rfl
    · unfold Pout
      simp only [update_append_natAdd, propB_clear, cr_zero, append_zero']

/-! ### The output's specification -/

theorem Sout_le (n : ℕ) : Sout n ≤ 10000 * (n + 1) ^ 3 := by
  unfold Sout HL.xS HL.xPreS
  nlinarith [Nat.zero_le n, Nat.zero_le (n * n), Nat.zero_le (n * n * n)]

theorem cube_bounds (n : ℕ) : n * n + 3 ≤ 10000 * (n + 1) ^ 3 ∧ (n * n + 1 + 2) * (n + 1) + 1 ≤ 10000 * (n + 1) ^ 3 ∧
    (n + 2 + 2) * (1 + 1) + 1 ≤ 10000 * (n + 1) ^ 3 ∧ 4 + 1 + 9 + 24 ≤ 10000 * (n + 1) ^ 3 := by
  have h2 : (n + 1) ^ 3 = (n + 1) * ((n + 1) * (n + 1)) := by ring
  rw [h2]
  have h3 : 1 ≤ (n + 1) * (n + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h4 : n * n + 3 ≤ 3 * ((n + 1) * (n + 1)) := by nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · have : (n * n + 1 + 2) * (n + 1) ≤ 3 * ((n + 1) * (n + 1)) * (n + 1) := Nat.mul_le_mul_right _ h4
    nlinarith
  · nlinarith
  · nlinarith

/-- **The formula part's output meets its specification.** -/
theorem out_part_proof (Θ : FullParams) :
    ∃ X₀, ∀ X ≥ X₀, ∃ (fOut : LS (NF X)) (P : Polynomial ℕ), OutSpec Θ X fOut P := by
  refine ⟨32, fun X hX => ⟨fOutL X hX, Polynomial.C 10000 * (Polynomial.X + 1) ^ 3, ?_⟩⟩
  intro n d h2 hne c hc v hvis hform hU h o
  have hd : d ≤ n := by omega
  set u := RegNode.exposed (Θ.rule d) v h
  have hev : (Polynomial.C 10000 * (Polynomial.X + 1) ^ 3 : Polynomial ℕ).eval n = 10000 * (n + 1) ^ 3 := by
    simp
  rw [hev]
  have hmsz : msz (stO Θ X d c v u o) ≤ n * n + 3 :=
    (msz_append_le _ _).trans (max_le (msz_fH Θ d c v hd hc) (msz_sbOutF d v u hd o))
  obtain ⟨hcube, hb1, hb2, hb3⟩ := cube_bounds n
  cases o with
  | none =>
    exact (fOut_none Θ X hX d c v u (hmsz.trans hcube)).mono hb3 le_rfl
  | some S =>
    exact (fOut_some Θ X hX d c v u S (hmsz.trans hcube) hb1 hb2 hcube).mono (Sout_le n) le_rfl

end

end FullParams

end RegularSampling
