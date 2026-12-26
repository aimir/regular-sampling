/-
  M5, formula nodes: the coin machine's type flag (`TySpec`).

  On the coin's scratch registers, `chL` builds the child's node state `nodeSt n d 0 (expose u S)`: it copies `n, d`,
  the exposed set and the decided entries, then runs the exposure programs `HL.xP`, `HL.xEP` (`HL.xA_eq`,
  `HL.xE_eq`). The classification program (`cls_leaf`), renamed onto that block, writes the child's type code; the
  flag `tR := [code = 2]` records whether the child is an FB-fallback node, and the block is cleared.
-/
import RegularSampling.Full.CoinPart
import RegularSampling.Full.FormOut
import RegularSampling.Full.RSNode
import RegularSampling.Full.ClsCost

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### The exposure wrappers on any layout -/

section Wrap

variable {N : ℕ}

/-- The exposure program's inputs `n, u, E, A, S`. -/
def inpG (rn ru rE rA rS : Fin N) : Fin 24 → Option (Fin N) := fun x =>
  if x = 0 then some rn else if x = 1 then some ru else if x = 2 then some rE
  else if x = 3 then some rA else if x = 4 then some rS else none

/-- The exposed set's inputs `u, E`. -/
def inpGE (ru rE : Fin N) : Fin 8 → Option (Fin N) := fun x =>
  if x = 0 then some ru else if x = 1 then some rE else none

/-- `κ = n² + 1`. -/
def KAg (rn : Fin N) : RM.LE N := .bin .add (.bin .mul (.var rn) (.var rn)) (.const 1)

/-- `κ = n + 2`. -/
def KEg (rn : Fin N) : RM.LE N := .bin .add (.var rn) (.const 2)

/-- The child's decided entries into `rA`. -/
def wAg (emb : Fin (24 + 1 + 5) → Fin N) (rT rn ru rE rA rS ron : Fin N) : LS N :=
  HL.hlWrap emb (inpG rn ru rE rA rS) rT (KAg rn) HL.xP 6 rA ron

/-- The child's exposed set into `rE`. -/
def wEg (emb : Fin (8 + 1 + 5) → Fin N) (rT rn ru rE ron : Fin N) : LS N :=
  HL.hlWrap emb (inpGE ru rE) rT (KEg rn) HL.xEP 5 rE ron

theorem wAg_run (emb : Fin (24 + 1 + 5) → Fin N) (hemb : Function.Injective emb) (rT rn ru rE rA rS ron : Fin N)
    (hT : ∀ i, emb i ≠ rT)
    (hr : ∀ i, emb i ≠ rn ∧ emb i ≠ ru ∧ emb i ≠ rE ∧ emb i ≠ rA ∧ emb i ≠ rS ∧ emb i ≠ ron)
    (hTr : rT ≠ rn ∧ rT ≠ ru ∧ rT ≠ rE ∧ rT ≠ rA ∧ rT ≠ rS ∧ rT ≠ ron) (hAo : rA ≠ ron)
    (τ : Fin N → ℕ) {n u E A S : ℕ} (hn : 0 < n) (hu : u < n) (hE : E < 2 ^ n) (hS : S < 2 ^ n)
    (hA : A < 2 ^ (n * n)) (h0 : τ rn = n) (h1 : τ ru = u) (h2 : τ rE = E) (h3 : τ rA = A) (h4 : τ rS = S)
    (hz : ∀ i, τ (emb i) = 0) (hTz : τ rT = 0) :
    LS.Run (wAg emb rT rn ru rE rA rS ron) τ (Function.update (Function.update τ rA (HL.xA n u E A S)) ron 0)
      (7 + 12 * (n * n + 1) + HL.xS n n + 9 * (24 + 1 + 5) + 40) (max (msz τ) ((n * n + 1 + 2) * (n + 1) + 1)) := by
  obtain ⟨hTn, hTu, hTE, hTA, hTS, hTo⟩ := hTr
  have hinp : ∀ x r, inpG rn ru rE rA rS x = some r → (∀ i, emb i ≠ r) ∧ r ≠ rT := by
    intro x r hx
    unfold inpG at hx
    split_ifs at hx <;> (obtain rfl := Option.some.inj hx)
    · exact ⟨fun i => (hr i).1, Ne.symm hTn⟩
    · exact ⟨fun i => (hr i).2.1, Ne.symm hTu⟩
    · exact ⟨fun i => (hr i).2.2.1, Ne.symm hTE⟩
    · exact ⟨fun i => (hr i).2.2.2.1, Ne.symm hTA⟩
    · exact ⟨fun i => (hr i).2.2.2.2.1, Ne.symm hTS⟩
  have hK : (KAg rn).eval (Function.update τ rT 1) = n * n + 1 := by
    simp [KAg, RM.LE.eval, BOp.f, Function.update_of_ne (Ne.symm hTn), h0]
  have hsrc : ∀ x : Fin 24, (HL.initSt (b := 1) (inpG rn ru rE rA rS) τ).s x =
      if x = 0 then (n : ℤ) else if x = 1 then (u : ℤ) else if x = 2 then (E : ℤ) else if x = 3 then (A : ℤ)
      else if x = 4 then (S : ℤ) else 0 := by
    intro x
    simp only [HL.initSt, HL.srcV, inpG]
    split_ifs <;> simp [h0, h1, h2, h3, h4]
  have p1 : n < 2 ^ (n * n + 1) := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by nlinarith))
  have p2 : 2 ^ n < 2 ^ (n * n + 1) := Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
  have p3 : 2 ^ (n * n) < 2 ^ (n * n + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hg : HL.Good (2 ^ (n * n + 1)) n (HL.initSt (b := 1) (inpG rn ru rE rA rS) τ) := by
    refine ⟨fun x => ?_, fun _ _ => by simp [HL.initSt], fun _ _ _ => by simp [HL.initSt]⟩
    rw [hsrc]
    split_ifs <;> simp <;> norm_cast <;> omega
  have hpre : HL.XIn n u E A S (HL.initSt (b := 1) (inpG rn ru rE rA rS) τ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hsrc] <;> simp
  obtain ⟨hrun, hpost⟩ := HL.hlWrap_run (O := 2 ^ (n * n + 1)) (L := n) emb hemb (inpG rn ru rE rA rS) rT
    (KAg rn) HL.xP 6 rA ron hT (fun i => (hr i).2.2.2.1) (fun i => (hr i).2.2.2.2.2) hTA hTo hAo hinp τ
    hz hTz hK rfl (HL.xP_HT hn le_rfl le_rfl hE hS hA hu) hg hpre
  rw [hpost] at hrun
  simp only [Int.toNat_natCast, Int.toNat_neg_natCast] at hrun
  rw [size_VB_pow] at hrun
  exact hrun.mono (by simp [KAg, RM.LE.steps]) le_rfl

theorem wEg_run (emb : Fin (8 + 1 + 5) → Fin N) (hemb : Function.Injective emb) (rT rn ru rE ron : Fin N)
    (hT : ∀ i, emb i ≠ rT) (hr : ∀ i, emb i ≠ ru ∧ emb i ≠ rE ∧ emb i ≠ ron)
    (hTr : rT ≠ rn ∧ rT ≠ ru ∧ rT ≠ rE ∧ rT ≠ ron) (hEo : rE ≠ ron)
    (τ : Fin N → ℕ) {n u E : ℕ} (hu : u < n) (hE : E < 2 ^ n) (h0 : τ rn = n) (h1 : τ ru = u) (h2 : τ rE = E)
    (hz : ∀ i, τ (emb i) = 0) (hTz : τ rT = 0) :
    LS.Run (wEg emb rT rn ru rE ron) τ (Function.update (Function.update τ rE (HL.xE u E)) ron 0)
      (4 + 12 * (n + 2) + (600 + u * 92) + 9 * (8 + 1 + 5) + 40) (max (msz τ) ((n + 2 + 2) * (1 + 1) + 1)) := by
  obtain ⟨hTn, hTu, hTE, hTo⟩ := hTr
  have hinp : ∀ x r, inpGE ru rE x = some r → (∀ i, emb i ≠ r) ∧ r ≠ rT := by
    intro x r hx
    unfold inpGE at hx
    split_ifs at hx <;> (obtain rfl := Option.some.inj hx)
    · exact ⟨fun i => (hr i).1, Ne.symm hTu⟩
    · exact ⟨fun i => (hr i).2.1, Ne.symm hTE⟩
  have hK : (KEg rn).eval (Function.update τ rT 1) = n + 2 := by
    simp [KEg, RM.LE.eval, BOp.f, Function.update_of_ne (Ne.symm hTn), h0]
  have hsrc : ∀ x : Fin 8, (HL.initSt (b := 1) (inpGE ru rE) τ).s x =
      if x = 0 then (u : ℤ) else if x = 1 then (E : ℤ) else 0 := by
    intro x
    simp only [HL.initSt, HL.srcV, inpGE]
    split_ifs <;> simp [h1, h2]
  have p1 : u < 2 ^ (n + 2) := hu.trans (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have p2 : 2 ^ n < 2 ^ (n + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hg : HL.Good (2 ^ (n + 2)) 1 (HL.initSt (b := 1) (inpGE ru rE) τ) := by
    refine ⟨fun x => ?_, fun _ _ => by simp [HL.initSt], fun _ _ _ => by simp [HL.initSt]⟩
    rw [hsrc]
    split_ifs <;> simp <;> norm_cast <;> omega
  have hpre : (HL.initSt (b := 1) (inpGE ru rE) τ).s 0 = u ∧ (HL.initSt (b := 1) (inpGE ru rE) τ).s 1 = E := by
    refine ⟨?_, ?_⟩ <;> rw [hsrc] <;> simp
  obtain ⟨hrun, hpost⟩ := HL.hlWrap_run (O := 2 ^ (n + 2)) (L := 1) emb hemb (inpGE ru rE) rT
    (KEg rn) HL.xEP 5 rE ron hT (fun i => (hr i).2.1) (fun i => (hr i).2.2) hTE hTo hEo hinp τ
    hz hTz hK rfl (HL.xEP_HT le_rfl hE hu) hg hpre
  rw [hpost] at hrun
  simp only [Int.toNat_natCast, Int.toNat_neg_natCast] at hrun
  rw [size_VB_pow] at hrun
  exact hrun.mono (by simp [KEg, RM.LE.steps]) le_rfl

end Wrap

/-! ### Registers of the type program -/

section Lay

variable (X : ℕ)

/-- A scratch register of the coin. -/
def scC (x : Fin X) : Fin (7 + abC X) := zR X (zS X x)

/-- A register of the proposal's block. -/
def pRC (i : Fin 64) : Fin (7 + abC X) := Fin.natAdd 7 (Fin.castAdd (2 + X) i)

theorem scC_val (x : Fin X) : (scC X x).val = 73 + x.val := by simp [scC, zR, zS]; omega

theorem pRC_val (i : Fin 64) : (pRC X i).val = 7 + i.val := by simp [pRC]

variable (w : ℕ) (hw : 48 + w ≤ X)

/-- The child's node-state block. -/
def blkC (i : Fin (14 + (w + 1))) : Fin (7 + abC X) := scC X ⟨2 + i.val, by omega⟩

/-- The exposure programs' registers. -/
def embAC (i : Fin (24 + 1 + 5)) : Fin (7 + abC X) := scC X ⟨17 + w + i.val, by omega⟩
def embEC (i : Fin (8 + 1 + 5)) : Fin (7 + abC X) := scC X ⟨17 + w + i.val, by omega⟩
def rTC : Fin (7 + abC X) := scC X ⟨47 + w, by omega⟩

/-- The top registers of the block. -/
abbrev bk (k : Fin 14) : Fin (7 + abC X) := blkC X w hw (Fin.castAdd (w + 1) k)

theorem blkC_val (i : Fin (14 + (w + 1))) : (blkC X w hw i).val = 75 + i.val := by
  simp [blkC, scC_val]; omega

theorem bk_val (k : Fin 14) : (bk X w hw k).val = 75 + k.val := by simp [blkC_val]

theorem embAC_val (i : Fin (24 + 1 + 5)) : (embAC X w hw i).val = 90 + w + i.val := by
  simp [embAC, scC_val]; omega

theorem embEC_val (i : Fin (8 + 1 + 5)) : (embEC X w hw i).val = 90 + w + i.val := by
  simp [embEC, scC_val]; omega

theorem rTC_val : (rTC X w hw).val = 120 + w := by simp [rTC, scC_val]; omega

theorem blkC_inj : Function.Injective (blkC X w hw) := fun i j h => by
  have := congrArg Fin.val h; rw [blkC_val, blkC_val] at this; exact Fin.ext (by omega)

/-- **The child's node state** on the block. -/
def chL : LS (7 + abC X) :=
  .seq (.assign (bk X w hw 0) (.var (pRC X 0))) (.seq (.assign (bk X w hw 1) (.var (pRC X 1)))
  (.seq (.assign (bk X w hw 2) (.var (pRC X 2))) (.seq (.assign (bk X w hw 3) (.var (pRC X 3)))
  (.seq (.assign (bk X w hw 5) (.const 1)) (.seq (.assign (bk X w hw 6) (.const 1))
  (.seq (wAg (embAC X w hw) (rTC X w hw) (bk X w hw 0) (pRC X 4) (bk X w hw 2) (bk X w hw 3) (pRC X 7) (bk X w hw 8))
    (wEg (embEC X w hw) (rTC X w hw) (bk X w hw 0) (pRC X 4) (bk X w hw 2) (bk X w hw 9))))))))

end Lay

/-! ### Merged states -/

theorem msz_merge_le {a b : ℕ} {f : Fin a → Fin b} (hf : Function.Injective f) (τ : Fin b → ℕ) (σ : Fin a → ℕ) :
    msz (merge f τ σ) ≤ max (msz σ) (msz τ) := by
  have h := msz_le_out hf (merge f τ σ)
  rw [merge_comp hf, mszOut_merge] at h
  exact h.trans (max_le_max le_rfl (mszOut_le_msz τ))

theorem update_merge_out {a b : ℕ} {f : Fin a → Fin b} (τ : Fin b → ℕ) (σ : Fin a → ℕ) {j : Fin b}
    (hj : ∀ i, f i ≠ j) (x : ℕ) : Function.update (merge f τ σ) j x = merge f (Function.update τ j x) σ := by
  funext k
  by_cases hk : ∃ i, f i = k
  · obtain ⟨i, rfl⟩ := hk
    rw [Function.update_of_ne (hj i)]
    have h : ∃ i', f i' = f i := ⟨i, rfl⟩
    simp only [merge, dif_pos h]
  · have hk' : ∀ i, f i ≠ k := fun i hi => hk ⟨i, hi⟩
    rw [merge_apply_of _ _ hk']
    by_cases hjk : k = j
    · subst hjk; simp
    · rw [Function.update_of_ne hjk, Function.update_of_ne hjk, merge_apply_of _ _ hk']

/-- An assignment into the block. -/
theorem run_assign_blk {a b : ℕ} {f : Fin a → Fin b} (hf : Function.Injective f) (τ : Fin b → ℕ) (σ : Fin a → ℕ)
    (i : Fin a) (e : RM.LE b) {x W : ℕ} (he : e.eval (merge f τ σ) = x) (hW : msz (merge f τ σ) ≤ W) :
    LS.Run (.assign (f i) e) (merge f τ σ) (merge f τ (Function.update σ i x)) (e.steps + 2) W := by
  have h := LS.Run.assign (f i) e hW
  rwa [he, update_merge hf] at h

/-! ### The child's node state -/

section ChRun

variable (X w : ℕ) (hw : 48 + w ≤ X)

theorem run_bk (τ : Fin (7 + abC X) → ℕ) (h h' : Fin 14 → ℕ) (k : Fin 14) (e : RM.LE (7 + abC X)) {x W : ℕ}
    (he : e.eval (merge (blkC X w hw) τ (Fin.append h 0)) = x) (hh : Function.update h k x = h')
    (hW : msz (merge (blkC X w hw) τ (Fin.append h 0)) ≤ W) :
    LS.Run (.assign (bk X w hw k) e) (merge (blkC X w hw) τ (Fin.append h 0))
      (merge (blkC X w hw) τ (Fin.append h' 0)) (e.steps + 2) W := by
  have r := run_assign_blk (blkC_inj X w hw) τ (Fin.append h 0) (Fin.castAdd (w + 1) k) e he hW
  rwa [update_append_castAdd, hh] at r

theorem merge_bk (τ : Fin (7 + abC X) → ℕ) (h : Fin 14 → ℕ) (k : Fin 14) :
    merge (blkC X w hw) τ (Fin.append h 0) (bk X w hw k) = h k := by
  rw [merge_apply (blkC_inj X w hw)]; simp

theorem merge_out (τ : Fin (7 + abC X) → ℕ) (σ : Fin (14 + (w + 1)) → ℕ) (r : Fin (7 + abC X))
    (hr : r.val < 75 ∨ 90 + w ≤ r.val) : merge (blkC X w hw) τ σ r = τ r :=
  merge_apply_of _ _ fun i hi => by
    have := congrArg Fin.val hi; rw [blkC_val] at this; have := i.isLt; omega

theorem upd_bk (τ : Fin (7 + abC X) → ℕ) (h : Fin 14 → ℕ) (k : Fin 14) (x : ℕ) :
    Function.update (merge (blkC X w hw) τ (Fin.append h 0)) (bk X w hw k) x =
      merge (blkC X w hw) τ (Fin.append (Function.update h k x) 0) := by
  rw [update_merge (blkC_inj X w hw), update_append_castAdd]

/-- `chL`'s operation count. -/
def chS (n : ℕ) : ℕ :=
  18 + (7 + 12 * (n * n + 1) + HL.xS n n + 9 * (24 + 1 + 5) + 40) +
    (4 + 12 * (n + 2) + (600 + n * 92) + 9 * (8 + 1 + 5) + 40)

theorem topR_zero : topR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = 0 := by funext j; fin_cases j <;> rfl

/-- **The child's node state**, from any state with the node's data in the proposal's block and the block's
registers zero. -/
theorem chL_run_gen {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) (hd : d ≤ n)
    (τ0 : Fin (7 + abC X) → ℕ) {W : ℕ} (hm0 : msz τ0 ≤ W)
    (vsc : ∀ x : Fin X, 2 ≤ x.val → x.val < 48 + w → τ0 (scC X x) = 0)
    (vp : ∀ i : Fin 64, τ0 (pRC X i) = Function.update (propB n d (encE v.E) (encA v.A) u 0) 7 (encE S) i)
    (hW1 : (n * n + 1 + 2) * (n + 1) + 1 ≤ W) (hW2 : (n + 2 + 2) * (1 + 1) + 1 ≤ W) :
    LS.Run (chL X w hw) τ0 (merge (blkC X w hw) τ0 (nodeSt (w + 1) n d 0 (v.expose u S))) (chS n) W := by
  have hn : 0 < n := u.pos
  have hinj := blkC_inj X w hw
  have hE := encE_lt v.E
  have hA := encA_lt v.A
  have hS := encE_lt S
  have nnW : n * n + 3 ≤ W := le_trans (by nlinarith) hW1
  have e0 : merge (blkC X w hw) τ0 (Fin.append (topR 0 0 0 0 0 0 0 0 0 0 0 0 0 0) 0) = τ0 := by
    have hb : τ0 ∘ blkC X w hw = 0 := funext fun i => vsc ⟨2 + i.val, by omega⟩ (Nat.le_add_right _ _) (by show 2 + i.val < 48 + w; have := i.isLt; omega)
    have := merge_self hinj τ0
    rwa [hb, ← append_zero', ← topR_zero] at this
  have mH : ∀ h : Fin 14 → ℕ, (∀ i, Nat.size (h i) ≤ n * n + 3) →
      msz (merge (blkC X w hw) τ0 (Fin.append h 0)) ≤ W := fun h hh =>
    (msz_merge_le hinj _ _).trans (max_le ((msz_append_le _ _).trans
      (max_le ((RM.msz_le_of _ _ hh).trans nnW) (by rw [msz_zero_fn]; omega))) hm0)
  have sn : Nat.size n ≤ n * n + 3 := size_le_nn le_rfl
  have sd : Nat.size d ≤ n * n + 3 := size_le_nn hd
  have sE : Nat.size (encE v.E) ≤ n * n + 3 := size_le_nn' (size_encE_le _)
  have sA : Nat.size (encA v.A) ≤ n * n + 3 := size_le_nn' (size_encA_le _)
  have s1 : Nat.size 1 ≤ n * n + 3 := by rw [Nat.size_one]; omega
  have hxA : HL.xA n u (encE v.E) (encA v.A) (encE S) < 2 ^ (n * n) := HL.xPart_lt _ _ _ _ _ (n * n)
  have hxE : HL.xE u (encE v.E) < 2 ^ (n + 1) := by
    have : 2 ^ (u : ℕ) < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) u.2
    unfold HL.xE; rw [pow_succ]; split_ifs <;> omega
  have sxA : Nat.size (HL.xA n u (encE v.E) (encA v.A) (encE S)) ≤ n * n + 3 :=
    (Nat.size_le.2 hxA).trans (by omega)
  have sxE : Nat.size (HL.xE u (encE v.E)) ≤ n * n + 3 := (Nat.size_le.2 hxE).trans (by nlinarith)
  have po : ∀ i : Fin 64, (pRC X i).val < 75 := fun i => by rw [pRC_val]; omega
  have r1 := run_bk X w hw τ0 (topR 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (topR n 0 0 0 0 0 0 0 0 0 0 0 0 0) 0
    (.var (pRC X 0)) (x := n) (by show merge _ _ _ _ = _; rw [merge_out X w hw _ _ _ (Or.inl (po 0)), vp]; rfl)
    (by funext j; fin_cases j <;> rfl) (mH _ fun i => by fin_cases i <;> simp)
  have r2 := run_bk X w hw τ0 (topR n 0 0 0 0 0 0 0 0 0 0 0 0 0) (topR n d 0 0 0 0 0 0 0 0 0 0 0 0) 1
    (.var (pRC X 1)) (x := d) (by show merge _ _ _ _ = _; rw [merge_out X w hw _ _ _ (Or.inl (po 1)), vp]; rfl)
    (by funext j; fin_cases j <;> rfl) (mH _ fun i => by fin_cases i <;> simp <;> assumption)
  have r3 := run_bk X w hw τ0 (topR n d 0 0 0 0 0 0 0 0 0 0 0 0) (topR n d (encE v.E) 0 0 0 0 0 0 0 0 0 0 0) 2
    (.var (pRC X 2)) (x := encE v.E)
    (by show merge _ _ _ _ = _; rw [merge_out X w hw _ _ _ (Or.inl (po 2)), vp]; rfl)
    (by funext j; fin_cases j <;> rfl) (mH _ fun i => by fin_cases i <;> simp <;> assumption)
  have r4 := run_bk X w hw τ0 (topR n d (encE v.E) 0 0 0 0 0 0 0 0 0 0 0)
    (topR n d (encE v.E) (encA v.A) 0 0 0 0 0 0 0 0 0 0) 3
    (.var (pRC X 3)) (x := encA v.A)
    (by show merge _ _ _ _ = _; rw [merge_out X w hw _ _ _ (Or.inl (po 3)), vp]; rfl)
    (by funext j; fin_cases j <;> rfl) (mH _ fun i => by fin_cases i <;> simp <;> assumption)
  have r5 := run_bk X w hw τ0 (topR n d (encE v.E) (encA v.A) 0 0 0 0 0 0 0 0 0 0)
    (topR n d (encE v.E) (encA v.A) 0 1 0 0 0 0 0 0 0 0) 5 (.const 1) (x := 1) rfl
    (by funext j; fin_cases j <;> rfl) (mH _ fun i => by fin_cases i <;> simp <;> assumption)
  have r6 := run_bk X w hw τ0 (topR n d (encE v.E) (encA v.A) 0 1 0 0 0 0 0 0 0 0)
    (topR n d (encE v.E) (encA v.A) 0 1 1 0 0 0 0 0 0 0) 6 (.const 1) (x := 1) rfl
    (by funext j; fin_cases j <;> rfl) (mH _ fun i => by fin_cases i <;> simp <;> first | assumption | omega)
  have hembA : Function.Injective (embAC X w hw) := fun i j h => Fin.ext (by
    have := congrArg Fin.val h; rw [embAC_val, embAC_val] at this; omega)
  have hembE : Function.Injective (embEC X w hw) := fun i j h => Fin.ext (by
    have := congrArg Fin.val h; rw [embEC_val, embEC_val] at this; omega)
  have nA : ∀ (i : Fin (24 + 1 + 5)) (r : Fin (7 + abC X)), (r.val < 90 + w ∨ 120 + w ≤ r.val) →
      embAC X w hw i ≠ r := fun i r hr => ne_of_val (by rw [embAC_val]; have := i.isLt; omega)
  have nE : ∀ (i : Fin (8 + 1 + 5)) (r : Fin (7 + abC X)), (r.val < 90 + w ∨ 120 + w ≤ r.val) →
      embEC X w hw i ≠ r := fun i r hr => ne_of_val (by rw [embEC_val]; have := i.isLt; omega)
  have nT : ∀ r : Fin (7 + abC X), r.val < 90 + w → rTC X w hw ≠ r := fun r hr =>
    ne_of_val (by rw [rTC_val]; omega)
  have vb : ∀ k : Fin 14, (bk X w hw k).val < 90 + w := fun k => by rw [bk_val]; have := k.isLt; omega
  have vp' : ∀ i : Fin 64, (pRC X i).val < 90 + w := fun i => by rw [pRC_val]; have := i.isLt; omega
  have nb : ∀ k l : Fin 14, k ≠ l → bk X w hw k ≠ bk X w hw l := fun k l hkl h =>
    hkl (Fin.castAdd_injective _ _ (blkC_inj X w hw h))
  have hzA : ∀ (σ : Fin (14 + (w + 1)) → ℕ) i, merge (blkC X w hw) τ0 σ (embAC X w hw i) = 0 := fun σ i =>
    (merge_out X w hw _ _ _ (Or.inr (by rw [embAC_val]; omega))).trans (vsc ⟨17 + w + i.val, by omega⟩ (by show 2 ≤ 17 + w + i.val; omega) (by show 17 + w + i.val < 48 + w; omega))
  have hzE : ∀ (σ : Fin (14 + (w + 1)) → ℕ) i, merge (blkC X w hw) τ0 σ (embEC X w hw i) = 0 := fun σ i =>
    (merge_out X w hw _ _ _ (Or.inr (by rw [embEC_val]; omega))).trans (vsc ⟨17 + w + i.val, by omega⟩ (by show 2 ≤ 17 + w + i.val; omega) (by show 17 + w + i.val < 48 + w; omega))
  have hzT : ∀ (σ : Fin (14 + (w + 1)) → ℕ), merge (blkC X w hw) τ0 σ (rTC X w hw) = 0 := fun σ =>
    (merge_out X w hw _ _ _ (Or.inr (by rw [rTC_val]; omega))).trans (vsc ⟨47 + w, by omega⟩ (by show 2 ≤ 47 + w; omega) (by show 47 + w < 48 + w; omega))
  have hu4 : ∀ (σ : Fin (14 + (w + 1)) → ℕ), merge (blkC X w hw) τ0 σ (pRC X 4) = u := fun σ =>
    (merge_out X w hw _ _ _ (Or.inl (po 4))).trans (by rw [vp]; rfl)
  have hS7 : ∀ (σ : Fin (14 + (w + 1)) → ℕ), merge (blkC X w hw) τ0 σ (pRC X 7) = encE S := fun σ =>
    (merge_out X w hw _ _ _ (Or.inl (po 7))).trans (by rw [vp]; simp)
  have r7 := wAg_run (embAC X w hw) hembA (rTC X w hw) (bk X w hw 0) (pRC X 4) (bk X w hw 2) (bk X w hw 3)
    (pRC X 7) (bk X w hw 8) (fun i => nA i _ (Or.inr (by rw [rTC_val])))
    (fun i => ⟨nA i _ (Or.inl (vb 0)), nA i _ (Or.inl (vp' 4)), nA i _ (Or.inl (vb 2)), nA i _ (Or.inl (vb 3)),
      nA i _ (Or.inl (vp' 7)), nA i _ (Or.inl (vb 8))⟩)
    ⟨nT _ (vb 0), nT _ (vp' 4), nT _ (vb 2), nT _ (vb 3), nT _ (vp' 7), nT _ (vb 8)⟩ (nb 3 8 (by decide))
    (merge (blkC X w hw) τ0 (Fin.append (topR n d (encE v.E) (encA v.A) 0 1 1 0 0 0 0 0 0 0) 0))
    hn u.2 hE hS hA (merge_bk X w hw _ _ 0) (hu4 _) (merge_bk X w hw _ _ 2) (merge_bk X w hw _ _ 3) (hS7 _)
    (hzA _) (hzT _)
  have r7' := (r7.congr_out (by
    rw [upd_bk, upd_bk, show Function.update (Function.update (topR n d (encE v.E) (encA v.A) 0 1 1 0 0 0 0 0 0 0) 3
      (HL.xA n u (encE v.E) (encA v.A) (encE S))) 8 0 =
      topR n d (encE v.E) (HL.xA n u (encE v.E) (encA v.A) (encE S)) 0 1 1 0 0 0 0 0 0 0 by
        funext j; fin_cases j <;> rfl])).mono le_rfl
    (max_le (mH _ fun i => by fin_cases i <;> simp <;> first | assumption | omega) hW1)
  have r8 := wEg_run (embEC X w hw) hembE (rTC X w hw) (bk X w hw 0) (pRC X 4) (bk X w hw 2) (bk X w hw 9)
    (fun i => nE i _ (Or.inr (by rw [rTC_val])))
    (fun i => ⟨nE i _ (Or.inl (vp' 4)), nE i _ (Or.inl (vb 2)), nE i _ (Or.inl (vb 9))⟩)
    ⟨nT _ (vb 0), nT _ (vp' 4), nT _ (vb 2), nT _ (vb 9)⟩ (nb 2 9 (by decide))
    (merge (blkC X w hw) τ0
      (Fin.append (topR n d (encE v.E) (HL.xA n u (encE v.E) (encA v.A) (encE S)) 0 1 1 0 0 0 0 0 0 0) 0))
    u.2 hE (merge_bk X w hw _ _ 0) (hu4 _) (merge_bk X w hw _ _ 2) (hzE _) (hzT _)
  have r8' := (r8.congr_out (by
    rw [upd_bk, upd_bk, show Function.update (Function.update
      (topR n d (encE v.E) (HL.xA n u (encE v.E) (encA v.A) (encE S)) 0 1 1 0 0 0 0 0 0 0) 2
      (HL.xE u (encE v.E))) 9 0 =
      topR n d (HL.xE u (encE v.E)) (HL.xA n u (encE v.E) (encA v.A) (encE S)) 0 1 1 0 0 0 0 0 0 0 by
        funext j; fin_cases j <;> rfl])).mono le_rfl
    (max_le (mH _ fun i => by fin_cases i <;> simp <;> first | assumption | omega) hW2)
  rw [e0] at r1
  refine ((r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7'.seq r8'))))))).mono ?_ le_rfl).congr_out ?_
  · unfold chS
    simp only [RM.LE.steps]
    have : (u : ℕ) * 92 ≤ n * 92 := Nat.mul_le_mul_right _ u.2.le
    omega
  · rw [HL.xA_eq, HL.xE_eq]; rfl


theorem chL_run {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) (hd : d ≤ n)
    (z : Fin (2 + X) → ℕ) (hz1 : ∀ i, z i ≤ 1)
    (hz2 : ∀ x : Fin X, 2 ≤ x.val → z (zS X x) = 0) {W : ℕ} (hW1 : (n * n + 1 + 2) * (n + 1) + 1 ≤ W)
    (hW2 : (n + 2 + 2) * (1 + 1) + 1 ≤ W) :
    LS.Run (chL X w hw) (cst X n d (encE v.E) (encA v.A) u (encE S) z)
      (merge (blkC X w hw) (cst X n d (encE v.E) (encA v.A) u (encE S) z) (nodeSt (w + 1) n d 0 (v.expose u S)))
      (chS n) W := by
  have hn : 0 < n := u.pos
  have hinj := blkC_inj X w hw
  have hE := encE_lt v.E
  have hA := encA_lt v.A
  have hS := encE_lt S
  have hm0 : msz (cst X n d (encE v.E) (encA v.A) u (encE S) z) ≤ n * n + 3 := by
    rw [cst_eq]
    exact msz_cdat_le d v u S hd _ z (fun i => by fin_cases i <;> simp [cr]) hz1
  have vsc : ∀ x : Fin X, 2 ≤ x.val → cst X n d (encE v.E) (encA v.A) u (encE S) z (scC X x) = 0 := fun x hx => by
    simp only [cst, scC, zR, Fin.append_right]; exact hz2 x hx
  have vp : ∀ i : Fin 64, cst X n d (encE v.E) (encA v.A) u (encE S) z (pRC X i) =
      Function.update (propB n d (encE v.E) (encA v.A) u 0) 7 (encE S) i := fun i => by
    simp only [cst, pRC, Fin.append_right, Fin.append_left]
  have nnW : n * n + 3 ≤ W := le_trans (by nlinarith) hW1
  exact chL_run_gen X w hw d v u S hd _ (hm0.trans nnW) (fun x hx _ => vsc x hx) vp hW1 hW2

end ChRun

/-! ### The type flag -/

section Ty

/-- `[x = 2]`. -/
def eq2 {N : ℕ} (r : Fin N) : RM.LE N := .bin .sub (.bin .lt (.var r) (.const 3)) (.bin .lt (.var r) (.const 2))

theorem eq2_eval {N : ℕ} (r : Fin N) (τ : Fin N → ℕ) (t : NodeType) (h : τ r = tyCode t) :
    (eq2 r).eval τ = if t = .fbFallback then 1 else 0 := by
  simp only [eq2, RM.LE.eval, BOp.f, h]
  cases t <;> simp [tyCode]

variable (X w : ℕ) (hw : 48 + w ≤ X)

/-- Clearing the block. -/
def clrBk : LS (7 + abC X) :=
  .seq (.assign (blkC X w hw (tyR w)) (.const 0)) (.seq (.assign (bk X w hw 0) (.const 0))
  (.seq (.assign (bk X w hw 1) (.const 0)) (.seq (.assign (bk X w hw 2) (.const 0))
  (.seq (.assign (bk X w hw 3) (.const 0)) (.seq (.assign (bk X w hw 5) (.const 0))
    (.assign (bk X w hw 6) (.const 0)))))))

/-- **The type program**: the child's state, its classification, the flag, clearing. -/
def tyLp (cls : LS (14 + (w + 1))) : LS (7 + abC X) :=
  .seq (chL X w hw) (.seq (cls.rename (blkC X w hw))
    (.seq (.assign (scC X ⟨0, by omega⟩) (eq2 (blkC X w hw (tyR w)))) (clrBk X w hw)))

theorem run_bk' (τ : Fin (7 + abC X) → ℕ) (h h' : Fin 14 → ℕ) (t : Fin (w + 1) → ℕ) (k : Fin 14)
    (e : RM.LE (7 + abC X)) {x W : ℕ}
    (he : e.eval (merge (blkC X w hw) τ (Fin.append h t)) = x) (hh : Function.update h k x = h')
    (hW : msz (merge (blkC X w hw) τ (Fin.append h t)) ≤ W) :
    LS.Run (.assign (bk X w hw k) e) (merge (blkC X w hw) τ (Fin.append h t))
      (merge (blkC X w hw) τ (Fin.append h' t)) (e.steps + 2) W := by
  have r := run_assign_blk (blkC_inj X w hw) τ (Fin.append h t) (Fin.castAdd (w + 1) k) e he hW
  rwa [update_append_castAdd, hh] at r


theorem tyL_run (Θ : FullParams) (cls : LS (14 + (w + 1))) (Sp Bp : Polynomial ℕ) (hcls : ClsSpec w Θ cls Sp Bp)
    (hX : 2 ≤ X) {n d : ℕ} (v : RegNode n) (h : v.residual.Nonempty) (S : Finset (Fin n))
    (hc : CoinAt Θ n d v h S) (z : Fin (2 + X) → ℕ) (hz : ZOk X z) {W : ℕ}
    (hW1 : (n * n + 1 + 2) * (n + 1) + 1 ≤ W) (hW2 : (n + 2 + 2) * (1 + 1) + 1 ≤ W) (hWB : Bp.eval n ≤ W) :
    LS.Run (tyLp X w hw cls)
      (cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z)
      (cst X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
        (Function.update z (cTR X hX) (if Θ.nodeType d (cChild Θ d v h S) = .fbFallback then 1 else 0)))
      (chS n + Sp.eval n + 40) W := by
  unfold cChild
  have hd : d ≤ n := by have := hc.h2; omega
  have hinj := blkC_inj X w hw
  have nnW : n * n + 3 ≤ W := le_trans (by nlinarith) hW1
  set u := RegNode.exposed (Θ.rule d) v h with hu
  set c := v.expose u S with hcdef
  set x := if Θ.nodeType d c = .fbFallback then 1 else 0 with hx
  have sx : Nat.size x ≤ n * n + 3 := (Nat.size_le_size (show x ≤ 1 by rw [hx]; split_ifs <;> omega)).trans
    (by rw [Nat.size_one]; omega)
  have r1 := chL_run X w hw d v u S hd z hz.2.2 (fun x _ => hz.2.1 x) hW1 hW2
  have hm0 : msz (cst X n d (encE v.E) (encA v.A) u (encE S) z) ≤ n * n + 3 := by
    rw [cst_eq]
    exact msz_cdat_le d v u S hd _ z (fun i => by fin_cases i <;> simp [cr]) hz.2.2
  have vsc : ∀ x : Fin X, cst X n d (encE v.E) (encA v.A) u (encE S) z (scC X x) = 0 := fun x => by
    simp only [cst, scC, zR, Fin.append_right]; exact hz.2.1 x
  have hfin : Function.update (cst X n d (encE v.E) (encA v.A) u (encE S) z) (scC X ⟨0, by omega⟩) x =
      cst X n d (encE v.E) (encA v.A) u (encE S) (Function.update z (cTR X hX) x) := by
    rw [cst_eq, cst_eq, cdat_upd]
    exact update_append_natAdd _ _ _ _
  rw [← hfin]
  generalize cst X n d (encE v.E) (encA v.A) u (encE S) z = τ0 at r1 hm0 vsc ⊢
  -- the classification
  obtain ⟨hex, hst, hmb⟩ := hcls n d hc.h2 0 (by omega) c
  have sE : Nat.size (encE c.E) ≤ n * n + 3 := size_le_nn' (size_encE_le _)
  have sA : Nat.size (encA c.A) ≤ n * n + 3 := size_le_nn' (size_encA_le _)
  have sn : Nat.size n ≤ n * n + 3 := size_le_nn le_rfl
  have sd : Nat.size d ≤ n * n + 3 := size_le_nn hd
  have s1 : Nat.size 1 ≤ n * n + 3 := by rw [Nat.size_one]; omega
  have hcode : Nat.size (tyCode (Θ.nodeType d c)) ≤ n * n + 3 :=
    (Nat.size_le.2 (show tyCode (Θ.nodeType d c) < 2 ^ 3 by cases Θ.nodeType d c <;> simp [tyCode])).trans
      (by omega)
  have mA : ∀ (T : Fin (7 + abC X) → ℕ) (hT : msz T ≤ n * n + 3) (h : Fin 14 → ℕ) (t : Fin (w + 1) → ℕ),
      (∀ i, Nat.size (h i) ≤ n * n + 3) → (∀ i, Nat.size (t i) ≤ n * n + 3) →
      msz (merge (blkC X w hw) T (Fin.append h t)) ≤ W := fun T hT h t hh ht =>
    (msz_merge_le hinj _ _).trans (max_le ((msz_append_le _ _).trans
      (max_le ((RM.msz_le_of _ _ hh).trans nnW) ((RM.msz_le_of _ _ ht).trans nnW))) (hT.trans nnW))
  have hns : msz (nodeSt (w + 1) n d 0 c) ≤ W := by
    refine (msz_append_le _ _).trans (max_le ((RM.msz_le_of _ _ fun i => ?_).trans nnW) (by rw [msz_zero_fn]; omega))
    fin_cases i <;> simp <;> first | assumption | omega
  have rc : LS.Run cls (nodeSt (w + 1) n d 0 c) (clsSt w Θ n d 0 c) (Sp.eval n) W :=
    LS.Run.of_mb hex hst (hmb.trans hWB) hns
  have r2 := LS.Run.rename hinj (τ := merge (blkC X w hw) τ0 (nodeSt (w + 1) n d 0 c))
    (by rw [merge_comp hinj]; exact rc) (by rw [mszOut_merge]; exact (mszOut_le_msz _).trans (hm0.trans nnW))
  rw [merge_merge] at r2
  have hcs : clsSt w Θ n d 0 c = Fin.append (topR n d (encE c.E) (encA c.A) 0 1 1 0 0 0 0 0 0 0)
      (Function.update 0 0 (tyCode (Θ.nodeType d c))) := by
    unfold clsSt nodeSt topSt tyR; rw [update_append_natAdd]
  rw [hcs] at r2
  -- the flag
  have hW3 : msz (merge (blkC X w hw) τ0 (Fin.append (topR n d (encE c.E) (encA c.A) 0 1 1 0 0 0 0 0 0 0)
      (Function.update 0 0 (tyCode (Θ.nodeType d c))))) ≤ W :=
    mA _ hm0 _ _ (fun i => by fin_cases i <;> simp <;> first | assumption | omega)
      (fun i => by rw [Function.update_apply]; split_ifs <;> first | assumption | simp)
  have r3 := LS.Run.assign (scC X ⟨0, by omega⟩) (eq2 (blkC X w hw (tyR w))) hW3
  rw [eq2_eval _ _ (Θ.nodeType d c) (by rw [merge_apply hinj]; simp [tyR]),
    update_merge_out _ _ (fun i hi => by
      have := congrArg Fin.val hi; simp only [blkC_val, scC_val] at this; omega)] at r3
  rw [← hx] at r3
  have hT : msz (Function.update τ0 (scC X ⟨0, by omega⟩) x) ≤ n * n + 3 :=
    (RM.msz_update_le _ _ _).trans (max_le hm0 sx)
  have hTb : ∀ i, Function.update τ0 (scC X ⟨0, by omega⟩) x (blkC X w hw i) = 0 := fun i => by
    rw [Function.update_of_ne (fun e => by
      have := congrArg Fin.val e; simp only [blkC_val, scC_val] at this; omega)]
    exact vsc _
  generalize Function.update τ0 (scC X ⟨0, by omega⟩) x = T at r3 hT hTb
  -- clearing
  have r4 := run_assign_blk hinj T (Fin.append (topR n d (encE c.E) (encA c.A) 0 1 1 0 0 0 0 0 0 0)
      (Function.update 0 0 (tyCode (Θ.nodeType d c)))) (tyR w) (.const 0) (x := 0) rfl (mA _ hT _ _
    (fun i => by fin_cases i <;> simp <;> first | assumption | omega)
    (fun i => by rw [Function.update_apply]; split_ifs <;> first | assumption | simp))
  have z0 : Function.update (Function.update (0 : Fin (w + 1) → ℕ) 0 (tyCode (Θ.nodeType d c))) 0 0 = 0 := by
    rw [Function.update_idem]; funext j; by_cases hj : j = 0 <;> simp [hj]
  rw [show tyR w = Fin.natAdd 14 0 from rfl, update_append_natAdd, z0] at r4
  have r5 := run_bk X w hw T (topR n d (encE c.E) (encA c.A) 0 1 1 0 0 0 0 0 0 0)
    (topR 0 d (encE c.E) (encA c.A) 0 1 1 0 0 0 0 0 0 0) 0 (.const 0) (x := 0) rfl
    (by funext j; fin_cases j <;> rfl) (mA _ hT _ _ (fun i => by fin_cases i <;> simp <;> first | assumption | omega)
      (fun i => by simp))
  have r6 := run_bk X w hw T (topR 0 d (encE c.E) (encA c.A) 0 1 1 0 0 0 0 0 0 0)
    (topR 0 0 (encE c.E) (encA c.A) 0 1 1 0 0 0 0 0 0 0) 1 (.const 0) (x := 0) rfl
    (by funext j; fin_cases j <;> rfl) (mA _ hT _ _ (fun i => by fin_cases i <;> simp <;> first | assumption | omega)
      (fun i => by simp))
  have r7 := run_bk X w hw T (topR 0 0 (encE c.E) (encA c.A) 0 1 1 0 0 0 0 0 0 0)
    (topR 0 0 0 (encA c.A) 0 1 1 0 0 0 0 0 0 0) 2 (.const 0) (x := 0) rfl
    (by funext j; fin_cases j <;> rfl) (mA _ hT _ _ (fun i => by fin_cases i <;> simp <;> first | assumption | omega)
      (fun i => by simp))
  have r8 := run_bk X w hw T (topR 0 0 0 (encA c.A) 0 1 1 0 0 0 0 0 0 0)
    (topR 0 0 0 0 0 1 1 0 0 0 0 0 0 0) 3 (.const 0) (x := 0) rfl
    (by funext j; fin_cases j <;> rfl) (mA _ hT _ _ (fun i => by fin_cases i <;> simp <;> first | assumption | omega)
      (fun i => by simp))
  have r9 := run_bk X w hw T (topR 0 0 0 0 0 1 1 0 0 0 0 0 0 0)
    (topR 0 0 0 0 0 0 1 0 0 0 0 0 0 0) 5 (.const 0) (x := 0) rfl
    (by funext j; fin_cases j <;> rfl) (mA _ hT _ _ (fun i => by fin_cases i <;> simp <;> first | assumption | omega)
      (fun i => by simp))
  have r10 := run_bk X w hw T (topR 0 0 0 0 0 0 1 0 0 0 0 0 0 0)
    (topR 0 0 0 0 0 0 0 0 0 0 0 0 0 0) 6 (.const 0) (x := 0) rfl
    (by funext j; fin_cases j <;> rfl) (mA _ hT _ _ (fun i => by fin_cases i <;> simp <;> first | assumption | omega)
      (fun i => by simp))
  have hb : merge (blkC X w hw) T (Fin.append (topR 0 0 0 0 0 0 0 0 0 0 0 0 0 0) 0) = T := by
    rw [topR_zero, append_zero']
    have hb0 : T ∘ blkC X w hw = 0 := funext fun i => hTb i
    have := merge_self hinj T
    rwa [hb0] at this
  refine ((r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq (r8.seq (r9.seq r10))))))))).mono ?_
    le_rfl).congr_out hb
  simp only [eq2, RM.LE.steps]
  omega


theorem chS_le (n : ℕ) : chS n ≤ 10000 * (n + 1) ^ 3 := by
  have := Sout_le n
  unfold Sout at this; unfold chS; omega

open Polynomial in
/-- **The type flag's leaf.** -/
theorem coin_ty_proof (Θ : FullParams) (hΘ : Θ.Supported) :
    ∃ X₀, ∀ X ≥ X₀, ∀ hX : 2 ≤ X, ∃ (tyL : LS (7 + abC X)) (P : Polynomial ℕ), TySpec Θ X hX tyL P := by
  obtain ⟨w₀, hcls⟩ := Θ.cls_leaf_proof hΘ
  obtain ⟨cls, Sp, Bp, hc⟩ := hcls w₀ le_rfl
  refine ⟨48 + w₀, fun X hX hX2 => ⟨tyLp X w₀ hX cls,
    Sp + Bp + C 20000 * (Polynomial.X + C 1) ^ 3 + C 1000, ?_⟩⟩
  intro n d v h S hcd z hz
  have ev : (Sp + Bp + C 20000 * (Polynomial.X + C 1) ^ 3 + C 1000 : Polynomial ℕ).eval n =
      Sp.eval n + Bp.eval n + 20000 * (n + 1) ^ 3 + 1000 := by simp
  rw [ev]
  have h3 : (n * n + 1 + 2) * (n + 1) + 1 ≤ 20000 * (n + 1) ^ 3 := by nlinarith
  have h4 : (n + 2 + 2) * (1 + 1) + 1 ≤ 20000 * (n + 1) ^ 3 := by nlinarith
  have r := tyL_run X w₀ hX Θ cls Sp Bp hc hX2 v h S hcd z hz
    (W := Sp.eval n + Bp.eval n + 20000 * (n + 1) ^ 3 + 1000) (by omega) (by omega) (by omega)
  exact r.mono (by have := chS_le n; omega) le_rfl

end Ty

end

end FullParams

end RegularSampling
