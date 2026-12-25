/-
  Certified numerics on the machine: approximation programs from HL programs.

  * `compile_mc`, `compile_nnm`: the compiled program's constants have at most `max 2 (cmx s)` bits and its expressions
    at most 30 nodes, so the cost of a deterministic run (`detK`) is controlled by its operation count and register
    sizes alone.
  * `Impl.det_work`: a deterministic run implements declared work.
-/
import RegularSampling.Machine.RM.HLWrap
import RegularSampling.Machine.RM.RSApprox
import RegularSampling.Full.FBPair

namespace RegularSampling

namespace RM

namespace HL

open FullParams RM.Comp RegularSampling.Rand
open scoped ENNReal

variable {a b : ℕ}

/-! ### Constants and expression sizes of compiled programs -/

/-- The bits of an operand's constant. -/
def Arg.cmx : Arg a → ℕ
  | .v _ => 0
  | .c z => Nat.size z.natAbs

/-- The largest constant of an HL program, in bits. -/
def HS.cmx : HS a b → ℕ
  | .skip => 0
  | .op _ _ y z => max y.cmx z.cmx
  | .get _ _ i => i.cmx
  | .put _ i y => max i.cmx y.cmx
  | .seq s t => max s.cmx t.cmx
  | .ite c s t => max c.cmx (max s.cmx t.cmx)
  | .loop _ n s => max n.cmx s.cmx

theorem cArg_nn (y : Arg a) : (cArg (b := b) y).nn ≤ 3 := by
  cases y with
  | v x => simp [cArg, ev, LE.nn]
  | c z => simp only [cArg]; split_ifs <;> simp [eadd, esub, ev, ec, LE.nn]

theorem cArg_mc (y : Arg a) : (cArg (b := b) y).mc ≤ y.cmx := by
  cases y with
  | v x => simp [cArg, ev, LE.mc]
  | c z =>
    simp only [cArg, Arg.cmx]
    split_ifs with h
    · simp only [eadd, ev, ec, LE.mc, Nat.zero_max]; rw [show z.toNat = z.natAbs by omega]
    · simp only [esub, ev, ec, LE.mc, Nat.zero_max]; rw [show (-z).toNat = z.natAbs by omega]

theorem cOpE_nn (o : Op) {n : ℕ} (O X Y : RM.LE n) (hO : O.nn = 1) (hX : X.nn ≤ 3) (hY : Y.nn ≤ 3) :
    (cOpE o O X Y).nn ≤ 30 := by
  cases o <;> simp only [cOpE, eadd, esub, emul, ediv, emod, elt, ec, LE.nn, hO] <;> omega

theorem cOpE_mc (o : Op) {n : ℕ} (O X Y : RM.LE n) (hO : O.mc = 0) {C : ℕ} (hX : X.mc ≤ C) (hY : Y.mc ≤ C) :
    (cOpE o O X Y).mc ≤ max 2 C := by
  cases o <;> simp only [cOpE, eadd, esub, emul, ediv, emod, elt, ec, LE.mc, hO, Nat.size_one] <;>
    simp only [max_le_iff] <;> omega

theorem powC_nnm (y : Arg a) : (powC (cArg (b := b) y)).nnm ≤ 30 := by
  have := cArg_nn (b := b) y
  simp only [powC, LS.nnm, esub, emul, ev, ec, LE.nn]; omega

theorem powC_mc (y : Arg a) : (powC (cArg (b := b) y)).mc ≤ max 2 y.cmx := by
  have := cArg_mc (b := b) y
  simp only [powC, LS.mc, esub, emul, ev, ec, LE.mc, Nat.size_one, max_le_iff]; omega

theorem compile_nnm : ∀ s : HS a b, (compile s).nnm ≤ 30
  | .skip => by simp [compile, LS.nnm]
  | .op x o y z => cOpE_nn o _ _ _ rfl (cArg_nn y) (cArg_nn z)
  | .get x A i => by
    have := powC_nnm (b := b) i
    simp only [compile, LS.nnm, decE, emod, ediv, eadd, esub, emul, ev, ec, LE.nn, max_le_iff]; omega
  | .put A i y => by
    have := powC_nnm (b := b) i
    have := cArg_nn (b := b) y
    simp only [compile, LS.nnm, zzE, emod, ediv, eadd, esub, emul, elt, ev, ec, LE.nn, max_le_iff]; omega
  | .seq s t => by
    have := compile_nnm s; have := compile_nnm t
    simp only [compile, LS.nnm, max_le_iff]; omega
  | .ite c s t => by
    have := compile_nnm s; have := compile_nnm t; have := cArg_nn (b := b) c
    simp only [compile, LS.nnm, eadd, elt, ev, LE.nn, max_le_iff]; omega
  | .loop x n s => by
    have := compile_nnm s; have := cArg_nn (b := b) n
    simp only [compile, LS.nnm, eadd, esub, ev, ec, LE.nn, max_le_iff]; omega

theorem compile_mc : ∀ s : HS a b, (compile s).mc ≤ max 2 s.cmx
  | .skip => by simp [compile, LS.mc]
  | .op x o y z => by
    have hy := cArg_mc (b := b) y; have hz := cArg_mc (b := b) z
    exact (cOpE_mc o (ev rO) _ _ rfl (le_max_left _ _ |>.trans' hy) (le_max_right _ _ |>.trans' hz)).trans
      (by simp [HS.cmx])
  | .get x A i => by
    have hp := powC_mc (b := b) i
    have h2 : Nat.size 2 ≤ 2 := Nat.size_le.2 (by norm_num)
    simp only [compile, LS.mc, decE, emod, ediv, eadd, esub, emul, ev, ec, LE.mc, Nat.size_one, Nat.size_zero,
      HS.cmx, max_le_iff]
    omega
  | .put A i y => by
    have hp := powC_mc (b := b) i
    have hy := cArg_mc (b := b) y
    have h2 : Nat.size 2 ≤ 2 := Nat.size_le.2 (by norm_num)
    simp only [compile, LS.mc, zzE, emod, ediv, eadd, esub, emul, elt, ev, ec, LE.mc, Nat.size_one,
      Nat.size_zero, HS.cmx, max_le_iff]
    omega
  | .seq s t => by
    have := compile_mc s; have := compile_mc t
    simp only [compile, LS.mc, HS.cmx, max_le_iff] at *; omega
  | .ite c s t => by
    have := compile_mc s; have := compile_mc t; have := cArg_mc (b := b) c
    simp only [compile, LS.mc, eadd, elt, ev, LE.mc, HS.cmx, max_le_iff] at *; omega
  | .loop x n s => by
    have := compile_mc s; have := cArg_mc (b := b) n
    simp only [compile, LS.mc, eadd, esub, ev, ec, LE.mc, Nat.size_one, HS.cmx, max_le_iff] at *; omega

/-! ### Renaming and the wrapper -/

theorem le_mc_rename {n m : ℕ} (f : Fin n → Fin m) : ∀ e : RM.LE n, (e.rename f).mc = e.mc
  | .var _ => rfl
  | .const _ => rfl
  | .bin _ x y => by simp only [RM.LE.rename, LE.mc, le_mc_rename f x, le_mc_rename f y]

theorem le_nn_rename {n m : ℕ} (f : Fin n → Fin m) : ∀ e : RM.LE n, (e.rename f).nn = e.nn
  | .var _ => rfl
  | .const _ => rfl
  | .bin _ x y => by simp only [RM.LE.rename, LE.nn, le_nn_rename f x, le_nn_rename f y]

theorem ls_mc_rename {n m : ℕ} (f : Fin n → Fin m) : ∀ s : LS n, (s.rename f).mc = s.mc
  | .skip => rfl
  | .assign _ e => le_mc_rename f e
  | .seq s t => by simp only [LS.rename, LS.mc, ls_mc_rename f s, ls_mc_rename f t]
  | .ite c s t => by simp only [LS.rename, LS.mc, le_mc_rename f c, ls_mc_rename f s, ls_mc_rename f t]
  | .rep c s => by simp only [LS.rename, LS.mc, le_mc_rename f c, ls_mc_rename f s]

theorem ls_nnm_rename {n m : ℕ} (f : Fin n → Fin m) : ∀ s : LS n, (s.rename f).nnm = s.nnm
  | .skip => rfl
  | .assign _ e => le_nn_rename f e
  | .seq s t => by simp only [LS.rename, LS.nnm, ls_nnm_rename f s, ls_nnm_rename f t]
  | .ite c s t => by simp only [LS.rename, LS.nnm, le_nn_rename f c, ls_nnm_rename f s, ls_nnm_rename f t]
  | .rep c s => by simp only [LS.rename, LS.nnm, le_nn_rename f c, ls_nnm_rename f s]

theorem ldAll_mc {k n : ℕ} (emb : Fin k → Fin n) (E : Fin k → RM.LE n) {C : ℕ} (hE : ∀ i, (E i).mc ≤ C) :
    ∀ l : List (Fin k), (ldAll emb E l).mc ≤ C
  | [] => by simp [ldAll, LS.mc]
  | i :: l => by simp only [ldAll, LS.mc, max_le_iff]; exact ⟨hE i, ldAll_mc emb E hE l⟩

theorem ldAll_nnm {k n : ℕ} (emb : Fin k → Fin n) (E : Fin k → RM.LE n) {C : ℕ} (hE : ∀ i, (E i).nn ≤ C) :
    ∀ l : List (Fin k), (ldAll emb E l).nnm ≤ C
  | [] => by simp [ldAll, LS.nnm]
  | i :: l => by simp only [ldAll, LS.nnm, max_le_iff]; exact ⟨hE i, ldAll_nnm emb E hE l⟩

section Wrap

variable {n : ℕ}

theorem srcE_nn (inp : Fin a → Option (Fin n)) (x : Fin a) : (srcE inp x).nn = 1 := by
  unfold srcE; cases inp x <;> rfl

theorem srcE_mc (inp : Fin a → Option (Fin n)) (x : Fin a) : (srcE inp x).mc = 0 := by
  unfold srcE; cases inp x <;> simp [ec, ev, LE.mc]

theorem size_four : Nat.size 4 ≤ 3 := Nat.size_le.2 (by norm_num)

theorem ldE_nn (inp : Fin a → Option (Fin n)) (rT : Fin n) (i : Fin (a + b + 5)) : (ldE inp rT i).nn ≤ 3 := by
  unfold ldE; split_ifs <;> simp [eadd, emul, ev, ec, LE.nn, srcE_nn]

theorem ldE_mc (inp : Fin a → Option (Fin n)) (rT : Fin n) (i : Fin (a + b + 5)) : (ldE inp rT i).mc ≤ 3 := by
  have := size_four
  unfold ldE; split_ifs <;> simp [eadd, emul, ev, ec, LE.mc, srcE_mc, this]

theorem hlWrap_mc (emb : Fin (a + b + 5) → Fin n) (inp : Fin a → Option (Fin n)) (rT : Fin n) (K : RM.LE n)
    (P : HS a b) (res : Fin a) (op on : Fin n) :
    (hlWrap emb inp rT K P res op on).mc ≤ max 3 (max K.mc P.cmx) := by
  have h1 := ldAll_mc emb (ldE inp rT) (C := 3) (fun i => ldE_mc inp rT i) (List.finRange (a + b + 5))
  have h2 := ldAll_mc emb (fun _ => (.const 0 : RM.LE n)) (C := 3) (fun i => by simp [LE.mc])
    (List.finRange (a + b + 5))
  have h3 := compile_mc P
  have h4 := ls_mc_rename emb (compile P)
  simp only [hlWrap, LS.mc, ec, ev, eadd, esub, LE.mc, Nat.size_one, Nat.size_zero, max_le_iff]
  omega

theorem hlWrap_nnm (emb : Fin (a + b + 5) → Fin n) (inp : Fin a → Option (Fin n)) (rT : Fin n) (K : RM.LE n)
    (P : HS a b) (res : Fin a) (op on : Fin n) :
    (hlWrap emb inp rT K P res op on).nnm ≤ max 30 K.nn := by
  have h1 := ldAll_nnm emb (ldE inp rT) (C := 3) (fun i => ldE_nn inp rT i) (List.finRange (a + b + 5))
  have h2 := ldAll_nnm emb (fun _ => (.const 0 : RM.LE n)) (C := 3) (fun i => by simp [LE.nn])
    (List.finRange (a + b + 5))
  have h3 := compile_nnm P
  have h4 := ls_nnm_rename emb (compile P)
  simp only [hlWrap, LS.nnm, ec, ev, eadd, esub, LE.nn, max_le_iff]
  omega

end Wrap

/-! ### Deterministic runs implement declared work -/

theorem detK_mono {k b₀ S W C nn S' W' C' nn' : ℕ} (hS : S ≤ S') (hW : W ≤ W') (hC : C ≤ C') (hn : nn ≤ nn') :
    detK k b₀ S W C nn ≤ detK k b₀ S' W' C' nn' := by
  unfold detK
  refine Nat.mul_le_mul hS (opc_mono' ?_)
  have : nn * (W + C + 1) ≤ nn' * (W' + C' + 1) := Nat.mul_le_mul hn (by omega)
  omega

theorem Impl.det_work {n : ℕ} {e : ℕ} {s : LS n} {σ σ' : Fin n → ℕ} {S W : ℕ} (h : LS.Run s σ σ' S W)
    (C : ℕ) (hc : s.mc ≤ C) (hσ : msz σ ≤ W) (k b₀ c t : ℕ) {K : ℝ≥0∞}
    (hK : (detK k b₀ S W C s.nnm : ℝ≥0∞) ≤ K * ((c * (t + 1) ^ e : ℕ) + 1)) :
    Impl ((RS.det s).den k b₀ σ) (Rand.work c t) (fun _ => σ') K e := by
  refine ⟨fun G => ?_, ?_⟩
  · rw [RS.det_point, tsum_unit, Rand.dist_work, one_mul, h.exec]
  · rw [Rand.cost_work]
    exact (RS.cost_det_run h C hc hσ k b₀).trans hK

/-! ### Approximation programs from HL programs -/

section Apx

variable {ab : ℕ}

theorem natAdd_ne_vA (t : Fin ab) (i : Fin 7) : Fin.natAdd 7 t ≠ vA ab i := fun h => by
  have := congrArg Fin.val h
  simp only [vA, Fin.coe_natAdd, Fin.coe_castAdd] at this
  omega

theorem append_update_vA (r : Fin 7 → ℕ) (σ : Fin ab → ℕ) (i : Fin 7) (x : ℕ) :
    Function.update (Fin.append r σ) (vA ab i) x = Fin.append (Function.update r i x) σ := by
  funext t
  refine Fin.addCases (fun t => ?_) (fun t => ?_) t
  · rw [Fin.append_left]
    by_cases h : t = i
    · subst h; rw [show Fin.castAdd ab t = vA ab t from rfl, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (show Fin.castAdd ab t ≠ vA ab i from fun h' => h (Fin.castAdd_injective _ _ h')),
        Function.update_of_ne h, Fin.append_left]
  · rw [Function.update_of_ne (natAdd_ne_vA t i), Fin.append_right, Fin.append_right]

theorem apE_natAdd (σ : Fin ab → ℕ) (s : ℕ × ℕ) (r : Fin ab) : apE σ s (Fin.natAdd 7 r) = σ r := by
  simp only [apE, Fin.append_right]

theorem apE_vA0 (σ : Fin ab → ℕ) (s : ℕ × ℕ) : apE σ s (vA ab 0) = s.1 := by
  simp only [apE, vA, Fin.append_left]; rfl

theorem msz_apE (σ : Fin ab → ℕ) {j u : ℕ} (hu : u < 2 ^ j) : msz (apE σ (j, u)) ≤ max (j + 1) (msz σ) := by
  refine msz_append_cr _ σ (j + 1) fun i => ?_
  have hj : Nat.size j ≤ j := Nat.size_le.2 (Nat.lt_two_pow_self)
  have hu' : Nat.size u ≤ j := Nat.size_le.2 hu
  fin_cases i <;> simp [cr, Nat.size_zero, Nat.size_one] <;> omega

/-- **An HL program with a triple gives the approximation block of a machine coin.** The program `P` runs on
registers `7 + eσ i` (zero outside), reads its inputs through `inp` (`j` from coin register `0`), and writes
`A j` into variable `res`; the wrapper stores `A j` as `A⁺, A⁻` into coin registers `4, 5`. -/
theorem hlApx_impl {a b' : ℕ} (k b₀ : ℕ) (eσ : Fin (a + b' + 5) → Fin ab) (heσ : Function.Injective eσ)
    (inp : Fin a → Option (Fin (7 + ab))) (rT : Fin ab) (Kx : RM.LE (7 + ab)) (P : HS a b') (res : Fin a)
    (hT : ∀ i, eσ i ≠ rT)
    (hinp : ∀ x r, inp x = some r → (∀ i, Fin.natAdd 7 (eσ i) ≠ r) ∧ r ≠ Fin.natAdd 7 rT)
    (σ : Fin ab → ℕ) (hz : ∀ i, σ (eσ i) = 0) (hσT : σ rT = 0)
    (A : ℕ → ℤ) (c j u : ℕ) (hu : u < 2 ^ j) (Ka : ℝ≥0∞) (e : ℕ)
    {O L κ S : ℕ} {Pre Post : St a b' → Prop}
    (hK : Kx.eval (Function.update (apE σ (j, u)) (Fin.natAdd 7 rT) 1) = κ) (hO : O = 2 ^ κ)
    (h : HT O L Pre P Post S)
    (hg : Good O L (initSt (b := b') inp (apE σ (j, u)))) (hpre : Pre (initSt inp (apE σ (j, u))))
    (hpost : ∀ τ', Post τ' → τ'.s res = A j)
    (hcost : (detK k b₀ (Kx.steps + 12 * κ + S + 9 * (a + b' + 5) + 40)
      (max (max (j + 1) (msz σ)) (Nat.size (VB O L))) (max 3 (max Kx.mc P.cmx)) (max 30 Kx.nn) : ℝ≥0∞) ≤
        Ka * ((c * (c + j + 1) ^ e : ℕ) + 1)) :
    Impl ((RS.det (hlWrap (fun i => Fin.natAdd 7 (eσ i)) inp (Fin.natAdd 7 rT) Kx P res (vA ab 4)
      (vA ab 5))).den k b₀ (apE σ (j, u))) (Rand.work c (c + j)) (fun _ => apA σ A j u) Ka e := by
  have hna : ∀ x y : Fin ab, Fin.natAdd 7 x = Fin.natAdd 7 y → x = y := fun x y hxy =>
    Fin.ext (by have h' := congrArg Fin.val hxy; simp only [Fin.coe_natAdd] at h'; omega)
  have hemb : Function.Injective (fun i => Fin.natAdd 7 (eσ i)) := fun x y hxy => heσ (hna _ _ hxy)
  have h45 : vA ab 4 ≠ vA ab 5 := fun h' => by
    have := congrArg Fin.val h'; simp [vA] at this
  obtain ⟨hrun, hpo⟩ := hlWrap_run (fun i => Fin.natAdd 7 (eσ i)) hemb inp (Fin.natAdd 7 rT) Kx P res (vA ab 4)
    (vA ab 5) (fun i h' => hT i (hna _ _ h')) (fun i => natAdd_ne_vA _ _) (fun i => natAdd_ne_vA _ _)
    (natAdd_ne_vA _ _) (natAdd_ne_vA _ _) h45 hinp (apE σ (j, u)) (fun i => by rw [apE_natAdd, hz])
    (by rw [apE_natAdd, hσT]) hK hO h hg hpre
  have hs := hpost _ hpo
  have hfin : Function.update (Function.update (apE σ (j, u)) (vA ab 4)
      ((P.exec (initSt inp (apE σ (j, u)))).s res).toNat) (vA ab 5)
      (-(P.exec (initSt inp (apE σ (j, u)))).s res).toNat = apA σ A j u := by
    rw [hs, apE, apA, append_update_vA, append_update_vA]
    congr 1
    funext i; fin_cases i <;> rfl
  rw [hfin] at hrun
  refine Impl.det_work hrun _ (hlWrap_mc _ _ _ _ _ _ _ _) (le_max_left _ _) k b₀ c (c + j) (hcost.trans' ?_)
  have hm := msz_apE σ hu
  exact_mod_cast detK_mono le_rfl (max_le_max hm le_rfl) le_rfl (hlWrap_nnm _ _ _ _ _ _ _ _)

end Apx

end HL

end RM

end RegularSampling
