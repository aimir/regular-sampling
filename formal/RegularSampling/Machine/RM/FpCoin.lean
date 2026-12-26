/-
  Certified numerics on the machine: the coin programs' layout (`HS 160 24`).

  One work region (registers `0–95`, all arrays) runs the blocks in turn — each lifted by `castLE` — and their results
  are saved above it. Registers: inputs `96–108` (`n, d, E, A, u, S, j`, the parent's type code, the child's `E, A`,
  the child's type code, the BASE count, `p`), saved results `112–123`, flags `124, 125`, results `126–128`,
  expression scratch `140–159`. A predicate on the registers from `96` on (`HiDep`) survives every lifted block
  (`liftHT`), and every copy into the work region (`cpHT`).
-/
import RegularSampling.Machine.RM.FpPar
import RegularSampling.Machine.RM.HLSetSafe

namespace RegularSampling

namespace RM

namespace HL

open Num Finset

/-! ### The layout -/

/-- The coin programs' expressions. -/
abbrev EC := Ex 160 24

/-- The work region's embeddings. -/
def lR : Fin 96 → Fin 160 := fun x => Fin.castLE (by norm_num) x
def lA : Fin 24 → Fin 24 := fun B => B
def lR4 : Fin 40 → Fin 160 := fun x => Fin.castLE (by norm_num) x
def lA6 : Fin 6 → Fin 24 := fun B => Fin.castLE (by norm_num) B

theorem lR_inj : Function.Injective lR := fun x y h => Fin.castLE_injective _ h
theorem lA_inj : Function.Injective lA := fun x y h => h
theorem lR4_inj : Function.Injective lR4 := fun x y h => Fin.castLE_injective _ h
theorem lA6_inj : Function.Injective lA6 := fun x y h => Fin.castLE_injective _ h

/-- Predicates on the registers from `96` on. -/
def HiDep (R : St 160 24 → Prop) : Prop :=
  ∀ τ τ' : St 160 24, (∀ x : Fin 160, 96 ≤ x.val → τ'.s x = τ.s x) → R τ → R τ'

theorem HiDep.and {R R' : St 160 24 → Prop} (h : HiDep R) (h' : HiDep R') : HiDep fun τ => R τ ∧ R' τ :=
  fun τ τ' he hR => ⟨h τ τ' he hR.1, h' τ τ' he hR.2⟩

theorem hiDep_reg (x : Fin 160) (hx : 96 ≤ x.val) (v : ℤ) : HiDep fun τ => τ.s x = v :=
  fun τ τ' he h => (he x hx).trans h

/-- **A lifted block** keeps the registers from `96` on. -/
theorem liftHT {O L S : ℕ} {P Q : St 96 24 → Prop} {s : HS 96 24} (h : HT O L P s Q S) {R : St 160 24 → Prop}
    (hR : HiDep R) :
    HT O L (fun τ => P (pull lR lA τ) ∧ R τ) (s.rename lR lA) (fun τ => Q (pull lR lA τ) ∧ R τ) S :=
  h.rename lR_inj lA_inj fun τ σ hτ => hR τ _ (fun x hx => push_s_out τ σ fun y hy => by
    have := congrArg Fin.val hy; simp [lR] at this; omega) hτ

theorem liftHT4 {O L S : ℕ} {P Q : St 40 6 → Prop} {s : HS 40 6} (h : HT O L P s Q S) {R : St 160 24 → Prop}
    (hR : HiDep R) :
    HT O L (fun τ => P (pull lR4 lA6 τ) ∧ R τ) (s.rename lR4 lA6) (fun τ => Q (pull lR4 lA6 τ) ∧ R τ) S :=
  h.rename lR4_inj lA6_inj fun τ σ hτ => hR τ _ (fun x hx => push_s_out τ σ fun y hy => by
    have := congrArg Fin.val hy; simp [lR4] at this; omega) hτ

/-! ### Copies -/

/-- **A copy** `x := e` (an expression of the inputs, on scratch from `140`), keeping a predicate `R` that does not
see `x`, the scratch or the arrays. -/
theorem cpHT {O L K : ℕ} (hO1 : 1 ≤ O) (x : Fin 160) (e : EC) (hg : e.gv 140 = true) (hl : e.lc 0 = true)
    (hd : 140 + e.dep ≤ 160) {P R : St 160 24 → Prop} {v : ℤ}
    (hP : ∀ σ, P σ → e.Ok O L K [] σ ∧ e.ev [] σ = v ∧ R σ)
    (hR : ∀ σ τ, R σ → (∀ y : Fin 160, y.val < 140 → y ≠ x → τ.s y = σ.s y) → τ.A = σ.A → R τ) :
    HT O L P (asgP x 140 e) (fun τ => R τ ∧ τ.s x = v) (e.cb K L + 80) :=
  asg_HT hO1 140 K 140 x e P R v hg hl le_rfl hd hP hR

/-- **Copies** `x := y` for the listed pairs. -/
def cps : List (Fin 160 × Fin 160) → HS 160 24
  | [] => .skip
  | p :: l => .seq (asgP p.1 140 (.v p.2)) (cps l)

/-- The operation count of the copies. -/
def cpsS : List (Fin 160 × Fin 160) → ℕ
  | [] => 1
  | _ :: l => 160 + cpsS l

theorem cpsHT {O L : ℕ} (hO1 : 1 ≤ O) (val : Fin 160 → ℤ) :
    ∀ (l : List (Fin 160 × Fin 160)) {R : St 160 24 → Prop}, (l.map Prod.fst).Nodup →
      (∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.2) → (∀ p ∈ l, p.1.val < 140 ∧ p.2.val < 140) →
      (∀ σ τ, R σ → (∀ y : Fin 160, y.val < 140 → y ∉ l.map Prod.fst → τ.s y = σ.s y) → τ.A = σ.A → R τ) →
      HT O L (fun τ => R τ ∧ ∀ p ∈ l, τ.s p.2 = val p.2) (cps l) (fun τ => R τ ∧ ∀ p ∈ l, τ.s p.1 = val p.2)
        (cpsS l)
  | [], R, _, _, _, _ => by
    intro σ hg h
    exact ⟨trivial, ⟨h.1, by simp⟩, by simp [cps, cpsS]⟩
  | p :: l, R, hnd, hds, hlt, hR => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hp := hlt p (by simp)
    -- the first copy
    have a1 : HT O L (fun τ => R τ ∧ ∀ q ∈ p :: l, τ.s q.2 = val q.2) (asgP p.1 140 (.v p.2))
        (fun τ => (R τ ∧ ∀ q ∈ l, τ.s q.2 = val q.2) ∧ τ.s p.1 = val p.2) ((.v p.2 : EC).cb 0 L + 80) :=
      cpHT (K := 0) hO1 p.1 (.v p.2) (by simp [Ex.gv]; omega) rfl (by simp [Ex.dep])
        (fun σ h => ⟨trivial, h.2 p (by simp), h.1, fun q hq => h.2 q (by simp [hq])⟩)
        (fun σ τ h hs hA => ⟨hR σ τ h.1 (fun y hy hy' => hs y hy fun e => hy' (by simp [e])) hA,
          fun q hq => by rw [hs q.2 (hlt q (by simp [hq])).2 (hds p (by simp) q (by simp [hq])).symm]; exact h.2 q hq⟩)
    -- the rest
    have a2 := cpsHT (L := L) hO1 val l (R := fun τ => R τ ∧ τ.s p.1 = val p.2) hnd.2
      (fun a ha b hb => hds a (by simp [ha]) b (by simp [hb])) (fun q hq => hlt q (by simp [hq]))
      (fun σ τ h hs hA => ⟨hR σ τ h.1 (fun y hy hy' => hs y hy fun e => hy' (by simp [e])) hA,
        by rw [hs p.1 hp.1 hnd.1]; exact h.2⟩)
    have c := HT.seq hO1 a1 (a2.pre fun τ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩)
    refine (c.post ?_).weaken ?_
    · intro τ h
      refine ⟨h.1.1, fun q hq => ?_⟩
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact h.1.2
      · exact h.2 q hq
    · show (Ex.v p.2 : EC).cb 0 L + 80 + cpsS l ≤ 160 + cpsS l
      simp only [Ex.cb]; omega

/-! ### Facts about registers -/

/-- Register values. -/
def Facts (l : List (Fin 160 × ℤ)) (τ : St 160 24) : Prop := ∀ p ∈ l, τ.s p.1 = p.2

theorem Facts.append {l l' : List (Fin 160 × ℤ)} {τ : St 160 24} :
    Facts (l ++ l') τ ↔ Facts l τ ∧ Facts l' τ := by
  simp only [Facts, List.mem_append]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

/-- Facts on registers from `96` on survive the lifted blocks. -/
theorem Facts.hi {l : List (Fin 160 × ℤ)} (h : ∀ p ∈ l, 96 ≤ p.1.val) : HiDep (Facts l) :=
  fun τ τ' he hF p hp => (he p.1 (h p hp)).trans (hF p hp)

/-- Facts on registers below `140` and outside `W` survive writes to `W` and the scratch. -/
theorem Facts.keep {l : List (Fin 160 × ℤ)} {W : List (Fin 160)} (h : ∀ p ∈ l, p.1.val < 140 ∧ p.1 ∉ W) :
    ∀ σ τ : St 160 24, Facts l σ → (∀ y : Fin 160, y.val < 140 → y ∉ W → τ.s y = σ.s y) → τ.A = σ.A →
      Facts l τ :=
  fun σ τ hF hs _ p hp => (hs p.1 (h p hp).1 (h p hp).2).trans (hF p hp)

theorem Facts.keep1 {l : List (Fin 160 × ℤ)} {x : Fin 160} (h : ∀ p ∈ l, p.1.val < 140 ∧ p.1 ≠ x) :
    ∀ σ τ : St 160 24, Facts l σ → (∀ y : Fin 160, y.val < 140 → y ≠ x → τ.s y = σ.s y) → τ.A = σ.A →
      Facts l τ :=
  fun σ τ hF hs _ p hp => (hs p.1 (h p hp).1 (h p hp).2).trans (hF p hp)

/-! ### The coin program -/

/-- The values of a coin program's run. -/
structure CVals where
  n : ℕ
  d : ℕ
  E : ℕ
  A : ℕ
  u : ℕ
  S : ℕ
  j : ℕ
  tv : ℕ
  E' : ℕ
  A' : ℕ
  tc : ℕ
  Nc : ℕ
  a : Fin 6 → ℤ
  b : Fin 2 → ℤ
  c : Fin 4 → ℤ
  res : ℤ

namespace CVals

variable (V : CVals)

/-- The intended register values. -/
def val (y : Fin 160) : ℤ :=
  match y.val with
  | 96 => V.n | 97 => V.d | 98 => V.E | 99 => V.A | 100 => V.u | 101 => V.S | 102 => V.j | 103 => V.tv
  | 104 => V.E' | 105 => V.A' | 106 => V.tc | 107 => V.Nc | 108 => (V.j + 5 : ℕ)
  | 112 => V.a 0 | 113 => V.a 1 | 114 => V.a 2 | 115 => V.a 3 | 116 => V.a 4 | 117 => V.a 5
  | 118 => V.b 0 | 119 => V.b 1 | 120 => V.c 0 | 121 => V.c 1 | 122 => V.c 2 | 123 => V.c 3
  | 124 => if 3 < V.tc then 1 else 0 | 125 => if V.tc = 3 then 1 else 0 | 128 => V.res
  | _ => 0

/-- The region's values after the parent's block, the setup and the child's block. -/
def rV (y : Fin 160) : ℤ :=
  match y.val with
  | 69 => V.a 0 | 66 => V.a 1 | 53 => V.a 2 | 54 => V.a 3 | 55 => V.a 4 | 56 => V.a 5 | _ => 0
def rT (y : Fin 160) : ℤ := match y.val with | 12 => V.b 0 | 13 => V.b 1 | _ => 0

/-- The values the facts are about, by register. -/
def F (rs : List (Fin 160)) (τ : St 160 24) : Prop := ∀ r ∈ rs, τ.s r = V.val r

end CVals

/-- The registers of the inputs. -/
def rIn : List (Fin 160) := [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107]
def rZ : List (Fin 160) := [120, 121, 122, 123]
def rV : List (Fin 160) := [112, 113, 114, 115, 116, 117]
def rT : List (Fin 160) := [118, 119]
def rFl : List (Fin 160) := [124, 125]

def loadV : List (Fin 160 × Fin 160) := [(32, 96), (33, 97), (34, 98), (35, 99), (36, 100), (37, 108), (26, 101)]
def saveV : List (Fin 160 × Fin 160) := [(112, 69), (113, 66), (114, 53), (115, 54), (116, 55), (117, 56)]
def loadT : List (Fin 160 × Fin 160) := [(32, 96), (33, 97), (34, 98), (35, 99), (37, 103)]
def saveT : List (Fin 160 × Fin 160) := [(118, 12), (119, 13)]
def loadB : List (Fin 160 × Fin 160) := [(0, 112), (1, 113), (2, 114), (3, 115), (4, 116), (5, 117), (6, 118),
  (7, 119), (8, 120), (9, 121), (10, 122), (11, 123), (12, 106), (13, 107), (14, 102)]

/-- `p = j + 5`, the flags `[t_c ≥ 4]` and `[t_c = 3]`. -/
def pE : EC := .op .add (.v 102) (.c 5)
def isFE : EC := .op .lt (.c 3) (.v 106)
def isHE : EC := .op .eq (.v 106) (.c 3)

/-- The coin program's stages: the parent's block, the setup (with the flags), the combination. -/
def stV (bV : HS 96 24) : HS 160 24 :=
  .seq (asgP 108 140 pE) (.seq (cps loadV) (.seq (bV.rename lR lA) (cps saveV)))
def stT (bT : HS 40 6) : HS 160 24 :=
  .seq (cps loadT) (.seq (asgP 36 140 (.c 0)) (.seq (bT.rename lR4 lA6) (.seq (cps saveT)
    (.seq (asgP 124 140 isFE) (asgP 125 140 isHE)))))
def stB (bB : HS 96 24) : HS 160 24 := .seq (cps loadB) (.seq (bB.rename lR lA) (cps [(128, 20)]))

/-- **The coin program**: the parent's block, the setup, the child's part, the combination. -/
def coinPr (bV : HS 96 24) (bT : HS 40 6) (chP : HS 160 24) (bB : HS 96 24) : HS 160 24 :=
  .seq (stV bV) (.seq (stT bT) (.seq chP (stB bB)))

/-! ### The coin program's triple -/

/-- Checks on the register lists. -/
macro "lst" : tactic => `(tactic| simp [rIn, rZ, rV, rT, rFl, loadV, saveV, loadT, saveT, loadB])

namespace CVals

variable (V : CVals)

theorem F_append {l l' : List (Fin 160)} {τ : St 160 24} : V.F (l ++ l') τ ↔ V.F l τ ∧ V.F l' τ := by
  simp only [F, List.mem_append]
  exact ⟨fun h => ⟨fun r hr => h r (Or.inl hr), fun r hr => h r (Or.inr hr)⟩,
    fun h r hr => hr.elim (h.1 r) (h.2 r)⟩

theorem F_hi {l : List (Fin 160)} (h : ∀ r ∈ l, 96 ≤ r.val) : HiDep (V.F l) :=
  fun τ τ' he hF r hr => (he r (h r hr)).trans (hF r hr)

theorem F_keep {l W : List (Fin 160)} (h : ∀ r ∈ l, r.val < 140 ∧ r ∉ W) :
    ∀ σ τ : St 160 24, V.F l σ → (∀ y : Fin 160, y.val < 140 → y ∉ W → τ.s y = σ.s y) → τ.A = σ.A → V.F l τ :=
  fun σ τ hF hs _ r hr => (hs r (h r hr).1 (h r hr).2).trans (hF r hr)

theorem F_keep1 {l : List (Fin 160)} {x : Fin 160} (h : ∀ r ∈ l, r.val < 140 ∧ r ≠ x) :
    ∀ σ τ : St 160 24, V.F l σ → (∀ y : Fin 160, y.val < 140 → y ≠ x → τ.s y = σ.s y) → τ.A = σ.A → V.F l τ :=
  fun σ τ hF hs _ r hr => (hs r (h r hr).1 (h r hr).2).trans (hF r hr)

/-- Zeros. -/
def Z (l : List (Fin 160)) (τ : St 160 24) : Prop := ∀ r ∈ l, τ.s r = 0

end CVals

theorem Z_keep {l W : List (Fin 160)} (h : ∀ r ∈ l, r.val < 140 ∧ r ∉ W) :
    ∀ σ τ : St 160 24, CVals.Z l σ → (∀ y : Fin 160, y.val < 140 → y ∉ W → τ.s y = σ.s y) → τ.A = σ.A →
      CVals.Z l τ :=
  fun σ τ hF hs _ r hr => (hs r (h r hr).1 (h r hr).2).trans (hF r hr)

theorem Z_keep1 {l : List (Fin 160)} {x : Fin 160} (h : ∀ r ∈ l, r.val < 140 ∧ r ≠ x) :
    ∀ σ τ : St 160 24, CVals.Z l σ → (∀ y : Fin 160, y.val < 140 → y ≠ x → τ.s y = σ.s y) → τ.A = σ.A →
      CVals.Z l τ :=
  fun σ τ hF hs _ r hr => (hs r (h r hr).1 (h r hr).2).trans (hF r hr)

theorem Z_hi {l : List (Fin 160)} (h : ∀ r ∈ l, 96 ≤ r.val) : HiDep (CVals.Z l) :=
  fun τ τ' he hF r hr => (he r (h r hr)).trans (hF r hr)

/-- **The parent's stage**: `p`, the parent's block, its results saved. -/
theorem coin_stageV {O L SV : ℕ} (hO1 : 1 ≤ O) (V : CVals) (hO : V.j + 6 < O) {bV : HS 96 24}
    (hV : HT O L (fun σ => (PIn V.n V.d V.E V.A V.u (pull fL gL σ) ∧ σ.s 37 = ((V.j + 5 : ℕ) : ℤ)) ∧
      σ.s 26 = V.S) bV
      (fun σ => σ.s 69 = V.a 0 ∧ σ.s 66 = V.a 1 ∧ σ.s 53 = V.a 2 ∧ σ.s 54 = V.a 3 ∧ σ.s 55 = V.a 4 ∧
        σ.s 56 = V.a 5) SV) :
    HT O L (fun τ => V.F rIn τ ∧ CVals.Z rZ τ) (stV bV)
      (fun τ => (V.F (rIn ++ [108]) τ ∧ CVals.Z rZ τ) ∧ V.F rV τ)
      ((pE.cb 0 L + 80) + (cpsS loadV + (SV + cpsS saveV))) := by
  have hiR : HiDep fun τ => V.F (rIn ++ [108]) τ ∧ CVals.Z rZ τ :=
    (V.F_hi (by lst)).and (Z_hi (by lst))
  -- `p := j + 5`
  have s1 := cpHT (K := 0) (L := L) hO1 108 pE rfl rfl (by simp [pE, Ex.dep]) (P := fun τ => V.F rIn τ ∧ CVals.Z rZ τ)
    (R := fun τ => V.F rIn τ ∧ CVals.Z rZ τ) (v := ((V.j + 5 : ℕ) : ℤ))
    (fun σ h => by
      have h102 : σ.s 102 = V.j := h.1 102 (by lst)
      refine ⟨?_, ?_, h⟩
      · simp only [pE, Ex.Ok, Ex.ev, Op.f, h102]
        refine ⟨trivial, ?_, ?_, by simp⟩
        · rw [abs_of_nonneg (by norm_num)]; exact_mod_cast (show 5 < O by omega)
        · rw [abs_lt]; constructor <;> push_cast <;> omega
      · simp only [pE, Ex.ev, Op.f, h102]; push_cast; ring)
    (fun σ τ h hs hA => ⟨V.F_keep1 (by lst) σ τ h.1 hs hA, Z_keep1 (by lst) σ τ h.2 hs hA⟩)
  -- the loads
  have s2 := cpsHT (L := L) hO1 V.val loadV (R := fun τ => V.F (rIn ++ [108]) τ ∧ CVals.Z rZ τ) (by lst)
    (by lst) (by lst)
    (fun σ τ h hs hA => ⟨V.F_keep (by lst) σ τ h.1 hs hA, Z_keep (by lst) σ τ h.2 hs hA⟩)
  -- the parent's block
  have s3 := liftHT hV hiR
  -- the saves
  have s4 := cpsHT (L := L) hO1 V.rV saveV (R := fun τ => V.F (rIn ++ [108]) τ ∧ CVals.Z rZ τ) (by lst)
    (by lst) (by lst)
    (fun σ τ h hs hA => ⟨V.F_keep (by lst) σ τ h.1 hs hA, Z_keep (by lst) σ τ h.2 hs hA⟩)
  have c34 := HT.seq hO1 s3 (s4.pre fun τ h => ⟨h.2, by
    obtain ⟨h69, h66, h53, h54, h55, h56⟩ := h.1
    simp only [saveV, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨h69, h66, h53, h54, h55, h56⟩⟩)
  have c234 := HT.seq hO1 s2 (c34.pre fun τ h => ⟨⟨⟨⟨
      h.2 (32, 96) (by lst), h.2 (33, 97) (by lst), h.2 (34, 98) (by lst), h.2 (35, 99) (by lst),
      h.2 (36, 100) (by lst)⟩, h.2 (37, 108) (by lst)⟩, h.2 (26, 101) (by lst)⟩, h.1⟩)
  have c1234 := HT.seq hO1 s1 (c234.pre fun τ h => ⟨⟨by
      rw [V.F_append]; exact ⟨h.1.1, by simp only [CVals.F, List.forall_mem_cons, List.not_mem_nil,
        IsEmpty.forall_iff, implies_true, and_true]; exact h.2⟩, h.1.2⟩, by
      simp only [loadV, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      have hF := h.1.1
      exact ⟨hF 96 (by lst), hF 97 (by lst), hF 98 (by lst), hF 99 (by lst), hF 100 (by lst),
        h.2, hF 101 (by lst)⟩⟩)
  exact c1234.post fun τ h => ⟨h.1, by
    simp only [CVals.F, rV, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨h.2 (112, 69) (by lst), h.2 (113, 66) (by lst), h.2 (114, 53) (by lst), h.2 (115, 54) (by lst),
      h.2 (116, 55) (by lst), h.2 (117, 56) (by lst)⟩⟩

/-- **The setup stage**: the setup program, its results saved, the flags. -/
theorem coin_stageT {O L ST : ℕ} (hO1 : 1 ≤ O) (V : CVals) (hO : 4 < O) {bT : HS 40 6}
    (hT : HT O L (SIn V.n V.d V.E V.A V.tv) bT (fun σ => σ.s 12 = V.b 0 ∧ σ.s 13 = V.b 1) ST) :
    HT O L (fun τ => (V.F (rIn ++ [108]) τ ∧ CVals.Z rZ τ) ∧ V.F rV τ) (stT bT)
      (fun τ => ((V.F (rIn ++ [108]) τ ∧ CVals.Z rZ τ) ∧ V.F rV τ) ∧ V.F rT τ ∧ V.F rFl τ)
      (cpsS loadT + (((.c 0 : EC).cb 0 L + 80) + (ST + (cpsS saveT + ((isFE.cb 0 L + 80) +
        (isHE.cb 0 L + 80)))))) := by
  set R0 : St 160 24 → Prop := fun τ => (V.F (rIn ++ [108]) τ ∧ CVals.Z rZ τ) ∧ V.F rV τ with hR0
  have hiR : HiDep R0 := ((V.F_hi (by lst)).and (Z_hi (by lst))).and (V.F_hi (by lst))
  have kR : ∀ (W : List (Fin 160)), (∀ r ∈ rIn ++ [108], r.val < 140 ∧ r ∉ W) → (∀ r ∈ rZ, r.val < 140 ∧ r ∉ W) →
      (∀ r ∈ rV, r.val < 140 ∧ r ∉ W) →
      ∀ σ τ : St 160 24, R0 σ → (∀ y : Fin 160, y.val < 140 → y ∉ W → τ.s y = σ.s y) → τ.A = σ.A → R0 τ :=
    fun W h1 h2 h3 σ τ h hs hA => ⟨⟨V.F_keep h1 σ τ h.1.1 hs hA, Z_keep h2 σ τ h.1.2 hs hA⟩,
      V.F_keep h3 σ τ h.2 hs hA⟩
  have kR1 : ∀ (x : Fin 160), (∀ r ∈ rIn ++ [108], r.val < 140 ∧ r ≠ x) → (∀ r ∈ rZ, r.val < 140 ∧ r ≠ x) →
      (∀ r ∈ rV, r.val < 140 ∧ r ≠ x) →
      ∀ σ τ : St 160 24, R0 σ → (∀ y : Fin 160, y.val < 140 → y ≠ x → τ.s y = σ.s y) → τ.A = σ.A → R0 τ :=
    fun x h1 h2 h3 σ τ h hs hA => ⟨⟨V.F_keep1 h1 σ τ h.1.1 hs hA, Z_keep1 h2 σ τ h.1.2 hs hA⟩,
      V.F_keep1 h3 σ τ h.2 hs hA⟩
  -- the loads
  have t1 := cpsHT (L := L) hO1 V.val loadT (R := R0) (by lst) (by lst) (by lst) (kR _ (by lst) (by lst) (by lst))
  have t2 := cpHT (K := 0) (L := L) hO1 36 (.c 0) rfl rfl (by simp [Ex.dep])
    (P := fun τ => R0 τ ∧ ∀ p ∈ loadT, τ.s p.1 = V.val p.2)
    (R := fun τ => R0 τ ∧ ∀ p ∈ loadT, τ.s p.1 = V.val p.2) (v := 0)
    (fun σ h => ⟨by simp [Ex.Ok]; omega, rfl, h⟩)
    (fun σ τ h hs hA => ⟨kR1 36 (by lst) (by lst) (by lst) σ τ h.1 hs hA, fun p hp => by
      have hL : ∀ p ∈ loadT, p.1.val < 140 ∧ p.1 ≠ 36 := by lst
      rw [hs p.1 (hL p hp).1 (hL p hp).2]; exact h.2 p hp⟩)
  -- the setup
  have t3 := liftHT4 hT hiR
  -- the saves
  have t4 := cpsHT (L := L) hO1 V.rT saveT (R := R0) (by lst) (by lst) (by lst) (kR _ (by lst) (by lst) (by lst))
  -- the flags
  have t5 := cpHT (K := 0) (L := L) hO1 124 isFE rfl rfl (by simp [isFE, Ex.dep])
    (P := fun τ => R0 τ ∧ V.F rT τ) (R := fun τ => R0 τ ∧ V.F rT τ)
    (v := if 3 < V.tc then 1 else 0)
    (fun σ h => by
      have h106 : σ.s 106 = V.tc := h.1.1.1 106 (by lst)
      refine ⟨?_, ?_, h⟩
      · simp only [isFE, Ex.Ok, Ex.ev, Op.f, h106]
        refine ⟨by rw [abs_of_nonneg (by norm_num)]; exact_mod_cast (show 3 < O by omega), trivial, ?_, by simp⟩
        split_ifs <;> simp <;> omega
      · simp only [isFE, Ex.ev, Op.f, h106]
        by_cases h3 : 3 < V.tc
        · rw [if_pos h3, if_pos (by exact_mod_cast h3)]
        · rw [if_neg h3, if_neg (by exact_mod_cast h3)])
    (fun σ τ h hs hA => ⟨kR1 124 (by lst) (by lst) (by lst) σ τ h.1 hs hA, V.F_keep1 (by lst) σ τ h.2 hs hA⟩)
  have t6 := cpHT (K := 0) (L := L) hO1 125 isHE rfl rfl (by simp [isHE, Ex.dep])
    (P := fun τ => (R0 τ ∧ V.F rT τ) ∧ τ.s 124 = (if 3 < V.tc then 1 else 0))
    (R := fun τ => (R0 τ ∧ V.F rT τ) ∧ τ.s 124 = (if 3 < V.tc then 1 else 0))
    (v := if V.tc = 3 then 1 else 0)
    (fun σ h => by
      have h106 : σ.s 106 = V.tc := h.1.1.1.1 106 (by lst)
      refine ⟨?_, ?_, h⟩
      · simp only [isHE, Ex.Ok, Ex.ev, Op.f, h106]
        refine ⟨trivial, by rw [abs_of_nonneg (by norm_num)]; exact_mod_cast (show 3 < O by omega), ?_, by simp⟩
        split_ifs <;> simp <;> omega
      · simp only [isHE, Ex.ev, Op.f, h106]
        by_cases h3 : V.tc = 3
        · simp [h3]
        · rw [if_neg h3, if_neg (by exact_mod_cast h3)])
    (fun σ τ h hs hA => ⟨⟨kR1 125 (by lst) (by lst) (by lst) σ τ h.1.1 hs hA, V.F_keep1 (by lst) σ τ h.1.2 hs hA⟩,
      (hs 124 (by decide) (by decide)).trans h.2⟩)
  -- the chain
  have c56 := HT.seq hO1 t5 t6
  have c456 := HT.seq hO1 t4 (c56.pre fun τ h => ⟨h.1, by
    simp only [CVals.F, rT, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨h.2 (118, 12) (by lst), h.2 (119, 13) (by lst)⟩⟩)
  have c3456 := HT.seq hO1 t3 (c456.pre fun τ h => ⟨h.2, by
    simp only [saveT, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨h.1.1, h.1.2⟩⟩)
  have c23456 := HT.seq hO1 t2 (c3456.pre fun τ h => ⟨⟨⟨h.1.2 (32, 96) (by lst), h.1.2 (33, 97) (by lst),
    h.1.2 (34, 98) (by lst), h.1.2 (35, 99) (by lst), h.2⟩, h.1.2 (37, 103) (by lst)⟩, h.1.1⟩)
  have c := HT.seq hO1 t1 (c23456.pre fun τ h => h)
  refine (c.pre fun τ h => ⟨h, by
    simp only [loadT, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    have hF := h.1.1
    exact ⟨hF 96 (by lst), hF 97 (by lst), hF 98 (by lst), hF 99 (by lst), hF 103 (by lst)⟩⟩).post ?_
  intro τ h
  refine ⟨h.1.1.1, h.1.1.2, ?_⟩
  simp only [CVals.F, rFl, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨h.1.2, h.2⟩

/-- The combination block's input: the saved values, `t_c`, the BASE count and `j` in `0–14`. -/
def BIn (V : CVals) (σ : St 96 24) : Prop :=
  σ.s 0 = V.a 0 ∧ σ.s 1 = V.a 1 ∧ σ.s 2 = V.a 2 ∧ σ.s 3 = V.a 3 ∧ σ.s 4 = V.a 4 ∧ σ.s 5 = V.a 5 ∧
    σ.s 6 = V.b 0 ∧ σ.s 7 = V.b 1 ∧ σ.s 8 = V.c 0 ∧ σ.s 9 = V.c 1 ∧ σ.s 10 = V.c 2 ∧ σ.s 11 = V.c 3 ∧
    σ.s 12 = V.tc ∧ σ.s 13 = V.Nc ∧ σ.s 14 = V.j

/-- **The combination stage.** -/
theorem coin_stageB {O L SB : ℕ} (hO1 : 1 ≤ O) (V : CVals) {bB : HS 96 24}
    (hB : HT O L (BIn V) bB (fun σ => σ.s 20 = V.res) SB) :
    HT O L (fun τ => ((V.F (rIn ++ [108]) τ ∧ V.F rV τ) ∧ V.F rT τ) ∧ V.F rZ τ) (stB bB)
      (fun τ => τ.s 128 = V.res) (cpsS loadB + (SB + cpsS [(128, 20)])) := by
  have b1 := cpsHT (L := L) hO1 V.val loadB (R := fun _ => True) (by lst) (by lst) (by lst)
    (fun _ _ _ _ _ => trivial)
  have b2 := liftHT hB (R := fun _ => True) (fun _ _ _ _ => trivial)
  have b3 := cpsHT (L := L) hO1 (fun _ => V.res) [(128, 20)] (R := fun _ => True) (by lst) (by lst) (by lst)
    (fun _ _ _ _ _ => trivial)
  have c23 := HT.seq hO1 b2 (b3.pre fun τ h => ⟨trivial, fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp; exact h.1⟩)
  have c := HT.seq hO1 b1 (c23.pre fun τ h => ⟨⟨h.2 (0, 112) (by lst), h.2 (1, 113) (by lst), h.2 (2, 114) (by lst),
    h.2 (3, 115) (by lst), h.2 (4, 116) (by lst), h.2 (5, 117) (by lst), h.2 (6, 118) (by lst),
    h.2 (7, 119) (by lst), h.2 (8, 120) (by lst), h.2 (9, 121) (by lst), h.2 (10, 122) (by lst),
    h.2 (11, 123) (by lst), h.2 (12, 106) (by lst), h.2 (13, 107) (by lst), h.2 (14, 102) (by lst)⟩, trivial⟩)
  refine (c.pre fun τ h => ⟨trivial, ?_⟩).post fun τ h => by simpa using h.2
  intro p hp
  have hsrc : ∀ p ∈ loadB, p.2 ∈ rIn ++ [108] ∨ p.2 ∈ rV ∨ p.2 ∈ rT ∨ p.2 ∈ rZ := by lst
  rcases hsrc p hp with h1 | h1 | h1 | h1
  · exact h.1.1.1 _ h1
  · exact h.1.1.2 _ h1
  · exact h.1.2 _ h1
  · exact h.2 _ h1

/-- **The coin program's triple**, from the blocks' triples and the child's part. -/
theorem coinPr_HT {O L SV ST SC SB : ℕ} (hO1 : 1 ≤ O) (V : CVals) (hO : V.j + 6 < O) {bV : HS 96 24}
    {bT : HS 40 6} {chP : HS 160 24} {bB : HS 96 24}
    (hV : HT O L (fun σ => (PIn V.n V.d V.E V.A V.u (pull fL gL σ) ∧ σ.s 37 = ((V.j + 5 : ℕ) : ℤ)) ∧
      σ.s 26 = V.S) bV
      (fun σ => σ.s 69 = V.a 0 ∧ σ.s 66 = V.a 1 ∧ σ.s 53 = V.a 2 ∧ σ.s 54 = V.a 3 ∧ σ.s 55 = V.a 4 ∧
        σ.s 56 = V.a 5) SV)
    (hT : HT O L (SIn V.n V.d V.E V.A V.tv) bT (fun σ => σ.s 12 = V.b 0 ∧ σ.s 13 = V.b 1) ST)
    (hCh : HT O L (fun τ => ((V.F (rIn ++ [108]) τ ∧ CVals.Z rZ τ) ∧ V.F rV τ) ∧ V.F rT τ ∧ V.F rFl τ) chP
      (fun τ => ((V.F (rIn ++ [108]) τ ∧ V.F rV τ) ∧ V.F rT τ) ∧ V.F rZ τ) SC)
    (hB : HT O L (BIn V) bB (fun σ => σ.s 20 = V.res) SB) :
    HT O L (fun τ => V.F rIn τ ∧ CVals.Z rZ τ) (coinPr bV bT chP bB) (fun τ => τ.s 128 = V.res)
      (((pE.cb 0 L + 80) + (cpsS loadV + (SV + cpsS saveV))) +
        ((cpsS loadT + (((.c 0 : EC).cb 0 L + 80) + (ST + (cpsS saveT + ((isFE.cb 0 L + 80) +
          (isHE.cb 0 L + 80)))))) + (SC + (cpsS loadB + (SB + cpsS [(128, 20)]))))) :=
  HT.seq hO1 (coin_stageV hO1 V hO hV) (HT.seq hO1 (coin_stageT hO1 V (by omega) hT)
    (HT.seq hO1 hCh (coin_stageB hO1 V hB)))

/-! ### The child's parts -/

def loadH : List (Fin 160 × Fin 160) := [(32, 96), (33, 97), (34, 104), (35, 105)]
def loadC : List (Fin 160 × Fin 160) := [(32, 96), (33, 97), (34, 104), (35, 105), (37, 108)]
def saveC : List (Fin 160 × Fin 160) := [(120, 69), (121, 66), (122, 55), (123, 56)]

/-- The switching child's part: its two results from `r₁, r₂` into `120, 121`. -/
def chS (bH : HS 96 24) (r₁ r₂ : Fin 160) : HS 160 24 :=
  .seq (cps loadH) (.seq (asgP 36 140 (.c 0)) (.seq (bH.rename lR lA) (cps [(120, r₁), (121, r₂)])))

/-- The formula child's part. -/
def chC (bC : HS 96 24) : HS 160 24 :=
  .seq (cps loadC) (.seq (asgP 36 140 (.c 0)) (.seq (bC.rename lR lA) (cps saveC)))

/-- **The generic coin's child part**: the formula child, the hand-off child, or nothing. -/
def chG (bC bH : HS 96 24) : HS 160 24 := .ite (.v 124) (chC bC) (.ite (.v 125) (chS bH 51 52) .skip)

/-- The facts before the child's part. -/
def ChPre (V : CVals) (τ : St 160 24) : Prop :=
  ((V.F (rIn ++ [108]) τ ∧ CVals.Z rZ τ) ∧ V.F rV τ) ∧ V.F rT τ ∧ V.F rFl τ

/-- The facts after the child's part. -/
def ChPost (V : CVals) (τ : St 160 24) : Prop := ((V.F (rIn ++ [108]) τ ∧ V.F rV τ) ∧ V.F rT τ) ∧ V.F rZ τ

theorem chS_HT {O L SH : ℕ} (hO1 : 1 ≤ O) (V : CVals) {bH : HS 96 24} {r₁ r₂ : Fin 160}
    (hr : r₁.val < 96 ∧ r₂.val < 96) (hne : r₁ ≠ r₂)
    (hH : HT O L (fun σ => PIn V.n V.d V.E' V.A' 0 (pull fL gL σ)) bH
      (fun σ => σ.s (Fin.castLT r₁ (by omega)) = V.c 0 ∧ σ.s (Fin.castLT r₂ (by omega)) = V.c 1) SH)
    (hc : V.c 2 = 0 ∧ V.c 3 = 0) :
    HT O L (ChPre V) (chS bH r₁ r₂) (ChPost V)
      (cpsS loadH + (((.c 0 : EC).cb 0 L + 80) + (SH + cpsS [(120, r₁), (121, r₂)]))) := by
  set R0 : St 160 24 → Prop := fun τ => ((V.F (rIn ++ [108]) τ ∧ CVals.Z [122, 123] τ) ∧ V.F rV τ) ∧
    V.F rT τ ∧ V.F rFl τ with hR0
  have hiR : HiDep R0 := (((V.F_hi (by lst)).and (Z_hi (by simp))).and (V.F_hi (by lst))).and
    ((V.F_hi (by lst)).and (V.F_hi (by lst)))
  have kR : ∀ (W : List (Fin 160)), (∀ r ∈ rIn ++ [108], r.val < 140 ∧ r ∉ W) →
      (∀ r ∈ ([122, 123] : List (Fin 160)), r.val < 140 ∧ r ∉ W) → (∀ r ∈ rV, r.val < 140 ∧ r ∉ W) →
      (∀ r ∈ rT, r.val < 140 ∧ r ∉ W) → (∀ r ∈ rFl, r.val < 140 ∧ r ∉ W) →
      ∀ σ τ : St 160 24, R0 σ → (∀ y : Fin 160, y.val < 140 → y ∉ W → τ.s y = σ.s y) → τ.A = σ.A → R0 τ :=
    fun W h1 h2 h3 h4 h5 σ τ h hs hA => ⟨⟨⟨V.F_keep h1 σ τ h.1.1.1 hs hA, Z_keep h2 σ τ h.1.1.2 hs hA⟩,
      V.F_keep h3 σ τ h.1.2 hs hA⟩, V.F_keep h4 σ τ h.2.1 hs hA, V.F_keep h5 σ τ h.2.2 hs hA⟩
  have t1 := cpsHT (L := L) hO1 V.val loadH (R := R0) (by simp [loadH]) (by simp [loadH]) (by simp [loadH])
    (kR _ (by simp [rIn, loadH]) (by simp [loadH]) (by simp [rV, loadH]) (by simp [rT, loadH])
      (by simp [rFl, loadH]))
  have t2 := cpHT (K := 0) (L := L) hO1 36 (.c 0) rfl rfl (by simp [Ex.dep])
    (P := fun τ => R0 τ ∧ ∀ p ∈ loadH, τ.s p.1 = V.val p.2)
    (R := fun τ => R0 τ ∧ ∀ p ∈ loadH, τ.s p.1 = V.val p.2) (v := 0)
    (fun σ h => ⟨by simp [Ex.Ok]; omega, rfl, h⟩)
    (fun σ τ h hs hA => ⟨kR [36] (by simp [rIn]) (by simp) (by simp [rV]) (by simp [rT]) (by simp [rFl]) σ τ h.1
      (fun y hy hy' => hs y hy (by simpa using hy')) hA, fun p hp => by
      have hL : ∀ p ∈ loadH, p.1.val < 140 ∧ p.1 ≠ 36 := by simp [loadH]
      rw [hs p.1 (hL p hp).1 (hL p hp).2]; exact h.2 p hp⟩)
  have t3 := liftHT hH hiR
  have t4 := cpsHT (L := L) hO1 (fun y => if y = r₁ then V.c 0 else V.c 1) [(120, r₁), (121, r₂)] (R := R0)
    (by simp) (by simp; omega) (by simp; omega)
    (kR _ (by simp [rIn]) (by simp) (by simp [rV]) (by simp [rT]) (by simp [rFl]))
  have c34 := HT.seq hO1 t3 (t4.pre fun τ h => ⟨h.2, by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, if_pos,
      if_neg (Ne.symm hne)]
    exact ⟨h.1.1, h.1.2⟩⟩)
  have c234 := HT.seq hO1 t2 (c34.pre fun τ h => ⟨⟨h.1.2 (32, 96) (by simp [loadH]),
    h.1.2 (33, 97) (by simp [loadH]), h.1.2 (34, 104) (by simp [loadH]), h.1.2 (35, 105) (by simp [loadH]), h.2⟩,
    h.1.1⟩)
  have c := HT.seq hO1 t1 (c234.pre fun τ h => h)
  refine (c.pre fun τ h => ⟨⟨⟨⟨h.1.1.1, fun r hr => h.1.1.2 r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp [rZ])⟩, h.1.2⟩, h.2⟩, ?_⟩).post ?_
  · simp only [loadH, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    have hF := h.1.1.1
    exact ⟨hF 96 (by lst), hF 97 (by lst), hF 104 (by lst), hF 105 (by lst)⟩
  · intro τ h
    refine ⟨⟨⟨h.1.1.1.1, h.1.1.2⟩, h.1.2.1⟩, ?_⟩
    simp only [CVals.F, rZ, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    have h1 := h.2 (120, r₁) (by simp)
    have h2 := h.2 (121, r₂) (by simp)
    simp only [if_pos, if_neg (Ne.symm hne)] at h1 h2
    exact ⟨h1, h2, by rw [h.1.1.1.2 122 (by simp)]; exact hc.1.symm, by rw [h.1.1.1.2 123 (by simp)]; exact hc.2.symm⟩

theorem chC_HT {O L SC : ℕ} (hO1 : 1 ≤ O) (V : CVals) {bC : HS 96 24}
    (hC : HT O L (fun σ => PIn V.n V.d V.E' V.A' 0 (pull fL gL σ) ∧ σ.s 37 = ((V.j + 5 : ℕ) : ℤ)) bC
      (fun σ => σ.s 69 = V.c 0 ∧ σ.s 66 = V.c 1 ∧ σ.s 55 = V.c 2 ∧ σ.s 56 = V.c 3) SC) :
    HT O L (ChPre V) (chC bC) (ChPost V)
      (cpsS loadC + (((.c 0 : EC).cb 0 L + 80) + (SC + cpsS saveC))) := by
  set R0 : St 160 24 → Prop := fun τ => (V.F (rIn ++ [108]) τ ∧ V.F rV τ) ∧ V.F rT τ ∧ V.F rFl τ with hR0
  have hiR : HiDep R0 := ((V.F_hi (by lst)).and (V.F_hi (by lst))).and ((V.F_hi (by lst)).and (V.F_hi (by lst)))
  have kR : ∀ (W : List (Fin 160)), (∀ r ∈ rIn ++ [108], r.val < 140 ∧ r ∉ W) → (∀ r ∈ rV, r.val < 140 ∧ r ∉ W) →
      (∀ r ∈ rT, r.val < 140 ∧ r ∉ W) → (∀ r ∈ rFl, r.val < 140 ∧ r ∉ W) →
      ∀ σ τ : St 160 24, R0 σ → (∀ y : Fin 160, y.val < 140 → y ∉ W → τ.s y = σ.s y) → τ.A = σ.A → R0 τ :=
    fun W h1 h3 h4 h5 σ τ h hs hA => ⟨⟨V.F_keep h1 σ τ h.1.1 hs hA, V.F_keep h3 σ τ h.1.2 hs hA⟩,
      V.F_keep h4 σ τ h.2.1 hs hA, V.F_keep h5 σ τ h.2.2 hs hA⟩
  have t1 := cpsHT (L := L) hO1 V.val loadC (R := R0) (by simp [loadC]) (by simp [loadC]) (by simp [loadC])
    (kR _ (by simp [rIn, loadC]) (by simp [rV, loadC]) (by simp [rT, loadC]) (by simp [rFl, loadC]))
  have t2 := cpHT (K := 0) (L := L) hO1 36 (.c 0) rfl rfl (by simp [Ex.dep])
    (P := fun τ => R0 τ ∧ ∀ p ∈ loadC, τ.s p.1 = V.val p.2)
    (R := fun τ => R0 τ ∧ ∀ p ∈ loadC, τ.s p.1 = V.val p.2) (v := 0)
    (fun σ h => ⟨by simp [Ex.Ok]; omega, rfl, h⟩)
    (fun σ τ h hs hA => ⟨kR [36] (by simp [rIn]) (by simp [rV]) (by simp [rT]) (by simp [rFl]) σ τ h.1
      (fun y hy hy' => hs y hy (by simpa using hy')) hA, fun p hp => by
      have hL : ∀ p ∈ loadC, p.1.val < 140 ∧ p.1 ≠ 36 := by simp [loadC]
      rw [hs p.1 (hL p hp).1 (hL p hp).2]; exact h.2 p hp⟩)
  have t3 := liftHT hC hiR
  have t4 := cpsHT (L := L) hO1 (fun y => if y = 69 then V.c 0 else if y = 66 then V.c 1 else if y = 55 then V.c 2
    else V.c 3) saveC (R := R0) (by simp [saveC]) (by simp [saveC]) (by simp [saveC])
    (kR _ (by simp [rIn, saveC]) (by simp [rV, saveC]) (by simp [rT, saveC]) (by simp [rFl, saveC]))
  have c34 := HT.seq hO1 t3 (t4.pre fun τ h => ⟨h.2, by
    simp only [saveC, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Fin.reduceEq, if_true, if_false]
    · exact h.1.1
    · exact h.1.2.1
    · exact h.1.2.2.1
    · exact h.1.2.2.2⟩)
  have c234 := HT.seq hO1 t2 (c34.pre fun τ h => ⟨⟨⟨h.1.2 (32, 96) (by simp [loadC]),
    h.1.2 (33, 97) (by simp [loadC]), h.1.2 (34, 104) (by simp [loadC]), h.1.2 (35, 105) (by simp [loadC]), h.2⟩,
    h.1.2 (37, 108) (by simp [loadC])⟩, h.1.1⟩)
  have c := HT.seq hO1 t1 (c234.pre fun τ h => h)
  refine (c.pre fun τ h => ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2⟩, ?_⟩).post ?_
  · simp only [loadC, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    have hF := h.1.1.1
    exact ⟨hF 96 (by lst), hF 97 (by lst), hF 104 (by lst), hF 105 (by lst), hF 108 (by lst)⟩
  · intro τ h
    refine ⟨⟨h.1.1, h.1.2.1⟩, ?_⟩
    simp only [CVals.F, rZ, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    have h1 := h.2 (120, 69) (by simp [saveC])
    have h2 := h.2 (121, 66) (by simp [saveC])
    have h3 := h.2 (122, 55) (by simp [saveC])
    have h4 := h.2 (123, 56) (by simp [saveC])
    simp only [Fin.reduceEq, if_true, if_false] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩

/-- **The generic coin's child part**, by the child's type. -/
theorem chG_HT {O L SC SH : ℕ} (hO1 : 1 ≤ O) (V : CVals) {bC bH : HS 96 24}
    (hC : 3 < V.tc → HT O L (fun σ => PIn V.n V.d V.E' V.A' 0 (pull fL gL σ) ∧ σ.s 37 = ((V.j + 5 : ℕ) : ℤ)) bC
      (fun σ => σ.s 69 = V.c 0 ∧ σ.s 66 = V.c 1 ∧ σ.s 55 = V.c 2 ∧ σ.s 56 = V.c 3) SC)
    (hH : V.tc = 3 → HT O L (fun σ => PIn V.n V.d V.E' V.A' 0 (pull fL gL σ)) bH
      (fun σ => σ.s 51 = V.c 0 ∧ σ.s 52 = V.c 1) SH)
    (hH0 : V.tc = 3 → V.c 2 = 0 ∧ V.c 3 = 0) (hZ : V.tc < 3 → ∀ i, V.c i = 0) :
    HT O L (ChPre V) (chG bC bH) (ChPost V)
      (30 + max (cpsS loadC + (((.c 0 : EC).cb 0 L + 80) + (SC + cpsS saveC)))
        (30 + max (cpsS loadH + (((.c 0 : EC).cb 0 L + 80) + (SH + cpsS [(120, 51), (121, 52)]))) 1)) := by
  refine HT.ite (by simp) (fun σ hg ⟨h, hc⟩ => ?_) (HT.ite (by simp) (fun σ hg ⟨⟨h, h0⟩, hc⟩ => ?_)
    (fun σ hg ⟨⟨h, h0⟩, hc⟩ => ?_))
  · have h124 : σ.s 124 = if 3 < V.tc then 1 else 0 := h.2.2 124 (by lst)
    have htc : 3 < V.tc := by
      by_contra hn; rw [Arg.eval_v, h124, if_neg hn] at hc; exact hc rfl
    exact chC_HT hO1 V (hC htc) σ hg h
  · have h124 : σ.s 124 = if 3 < V.tc then 1 else 0 := h.2.2 124 (by lst)
    have h125 : σ.s 125 = if V.tc = 3 then 1 else 0 := h.2.2 125 (by lst)
    have htc : V.tc = 3 := by
      by_contra hn; rw [Arg.eval_v, h125, if_neg hn] at hc; exact hc rfl
    exact chS_HT hO1 V (by decide) (by decide) (hH htc) (hH0 htc) σ hg h
  · have h124 : σ.s 124 = if 3 < V.tc then 1 else 0 := h.2.2 124 (by lst)
    have h125 : σ.s 125 = if V.tc = 3 then 1 else 0 := h.2.2 125 (by lst)
    have htc : V.tc < 3 := by
      rw [Arg.eval_v, h124] at h0; rw [Arg.eval_v, h125] at hc
      split_ifs at h0 hc with e1 e2 <;> first | omega | simp at h0 hc
    refine ⟨trivial, ⟨⟨⟨h.1.1.1, h.1.2⟩, h.2.1⟩, ?_⟩, ?_⟩
    · show V.F rZ σ
      simp only [CVals.F, rZ, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      have hz := h.1.1.2
      exact ⟨by rw [hz 120 (by simp [rZ])]; exact (hZ htc 0).symm, by rw [hz 121 (by simp [rZ])]; exact (hZ htc 1).symm,
        by rw [hz 122 (by simp [rZ])]; exact (hZ htc 2).symm, by rw [hz 123 (by simp [rZ])]; exact (hZ htc 3).symm⟩
    · simp [HS.steps]

end HL

end RM

end RegularSampling
