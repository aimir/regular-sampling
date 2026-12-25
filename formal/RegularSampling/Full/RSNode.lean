/-
  M5, the node body: classification, then dispatch on the node type.

  The node body first computes the node's type code into scratch register 0 (`clsSt`), then runs the BASE part
  (types 0, 1), the FB-fallback part (2), the hand-off part (3) or the formula part (4, 5). Each part implements one
  attempt step at the nodes of its types (`PartSpec`); together with a classification program of polynomial cost
  they give the node specification (`nodeSpec_of_parts`).
-/
import RegularSampling.Full.RSTopMain

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-- The node type as a number. -/
def tyCode : NodeType → ℕ
  | .base => 0
  | .baseFallback => 1
  | .fbFallback => 2
  | .handoff => 3
  | .outOfBand => 4
  | .tame => 5

variable (w : ℕ)

/-- Scratch register `0` (the type code). -/
abbrev tyR : Fin (14 + (w + 1)) := Fin.natAdd 14 0

/-- The state after classification: the node's state with its type code in scratch register `0`. -/
def clsSt (Θ : FullParams) (n d c : ℕ) (v : RegNode n) : Fin (14 + (w + 1)) → ℕ :=
  Function.update (nodeSt (w + 1) n d c v) (tyR w) (tyCode (Θ.nodeType d v))

/-- **A part of the node body**: at the visited nodes (with `U > 0`) whose type satisfies `sel`, the program `R`
implements one attempt step from the classified state. -/
def PartSpec (Θ : FullParams) (e : ℕ) (R : RS (14 + (w + 1))) (sel : NodeType → Prop) (k : ℕ) (K : Polynomial ℕ) :
    Prop :=
  ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty → ∀ c ≤ 1, ∀ v,
    Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → 0 < Θ.U n d v → sel (Θ.nodeType d v) →
      Impl (R.den k 0 (clsSt w Θ n d c v)) (attemptBody (Θ.programs n d) v)
        (Sum.elim (nodeSt (w + 1) n d c) (exitSt (w + 1) n d c)) ((K.eval n : ℕ) : ℝ≥0∞) e

/-- **The classification's specification**: it writes the type code, in polynomially many steps on polynomially many
bits. -/
def ClsSpec (Θ : FullParams) (cls : LS (14 + (w + 1))) (S B : Polynomial ℕ) : Prop :=
  ∀ n d, 2 * d ≤ n - 1 → ∀ c ≤ 1, ∀ v : RegNode n,
    cls.exec (nodeSt (w + 1) n d c v) = clsSt w Θ n d c v ∧ cls.steps (nodeSt (w + 1) n d c v) ≤ S.eval n ∧
      cls.mb (nodeSt (w + 1) n d c v) ≤ B.eval n

/-- The node body: classify, then dispatch. -/
def nodeBody (cls : LS (14 + (w + 1))) (BR FR HR SR : RS (14 + (w + 1))) : RS (14 + (w + 1)) :=
  .seq (.det cls) (.ite (.bin .lt (.var (tyR w)) (.const 2)) BR
    (.ite (.bin .lt (.var (tyR w)) (.const 3)) FR (.ite (.bin .lt (.var (tyR w)) (.const 4)) HR SR)))

/-! ### Dispatch -/

section Dispatch
variable {a : ℕ} {α : Type} {e : ℕ}

theorem Impl.ite_pos {k b₀ : ℕ} {c : RM.LE a} {p q : RS a} {σ : Fin a → ℕ} (hc : c.eval σ ≠ 0) {r : Rand α}
    {F : α → Fin a → ℕ} {K K' : ℝ≥0∞} (h : Impl (p.den k b₀ σ) r F K e)
    (hw : ((condC k b₀ c σ + 2 * opc k (bitsE b₀ c σ) : ℕ) : ℝ≥0∞) ≤ K') :
    Impl ((RS.ite c p q).den k b₀ σ) r F (K + K') e := by
  have e0 : (RS.ite c p q).den k b₀ σ = Rand.bind (Rand.work (condC k b₀ c σ + 2 * opc k (bitsE b₀ c σ)) 0)
      fun _ => p.den k b₀ σ := by
    show Rand.bind _ (fun _ => if c.eval σ ≠ 0 then p.den k b₀ σ else q.den k b₀ σ) = _
    rw [if_pos hc]
  rw [e0]; exact Impl.work_left _ h hw

theorem Impl.ite_neg {k b₀ : ℕ} {c : RM.LE a} {p q : RS a} {σ : Fin a → ℕ} (hc : c.eval σ = 0) {r : Rand α}
    {F : α → Fin a → ℕ} {K K' : ℝ≥0∞} (h : Impl (q.den k b₀ σ) r F K e)
    (hw : ((condC k b₀ c σ + 2 * opc k (bitsE b₀ c σ) : ℕ) : ℝ≥0∞) ≤ K') :
    Impl ((RS.ite c p q).den k b₀ σ) r F (K + K') e := by
  have e0 : (RS.ite c p q).den k b₀ σ = Rand.bind (Rand.work (condC k b₀ c σ + 2 * opc k (bitsE b₀ c σ)) 0)
      fun _ => q.den k b₀ σ := by
    show Rand.bind _ (fun _ => if c.eval σ ≠ 0 then p.den k b₀ σ else q.den k b₀ σ) = _
    rw [if_neg (not_not.2 hc)]
  rw [e0]; exact Impl.work_left _ h hw

end Dispatch

theorem tyCode_le (t : NodeType) : tyCode t ≤ 5 := by cases t <;> simp [tyCode]

theorem size_clsSt_le (Θ : FullParams) (n d c : ℕ) (hd : d ≤ n) (hc : c ≤ 1) (v : RegNode n) :
    ∀ j, Nat.size (clsSt w Θ n d c v j) ≤ n * n + 3 := by
  intro j
  unfold clsSt
  by_cases hj : j = tyR w
  · subst hj; rw [Function.update_self]
    exact (Nat.size_le_size (tyCode_le _)).trans ((by decide : Nat.size 5 ≤ 3).trans (by omega))
  · rw [Function.update_of_ne hj]; exact (size_nodeSt_le (w + 1) n d c hd hc v j).trans (by omega)

/-- The cost of a type test. -/
theorem test_cost_le' (k j : ℕ) (hj : j ≤ 4) (σ : Fin (14 + (w + 1)) → ℕ) (M : ℕ) (hσ : ∀ i, Nat.size (σ i) ≤ M) :
    condC k 0 (.bin .lt (.var (tyR w)) (.const j)) σ + 2 * opc k (bitsE 0 (.bin .lt (.var (tyR w)) (.const j)) σ) ≤
      8 * opc k (M + 4) := by
  have hb : bitsE 0 (.bin .lt (.var (tyR w)) (.const j) : RM.LE (14 + (w + 1))) σ ≤ M + 4 := by
    have h1 := msz_le_of σ M hσ
    have h2 : (RM.LE.bin .lt (.var (tyR w)) (.const j) : RM.LE (14 + (w + 1))).mb σ ≤ 3 := by
      simp only [LE.mb, LE.eval, BOp.f, max_le_iff]
      refine ⟨⟨by simp, (Nat.size_le_size hj).trans (by decide)⟩, ?_⟩
      exact (Nat.size_le_size (Bool.toNat_le _)).trans (by simp)
    unfold bitsE; omega
  have hs : (RM.LE.bin .lt (.var (tyR w)) (.const j) : RM.LE (14 + (w + 1))).steps = 4 := rfl
  unfold condC; rw [hs]
  have := opc_mono' (k := k) hb
  omega

/-- The node body's constant. -/
def KNode (S B KB KF KH KS : Polynomial ℕ) (k n : ℕ) : ℕ :=
  KB.eval n + KF.eval n + KH.eval n + KS.eval n + 24 * opc k (n * n + 7) + S.eval n * opc k (n * n + 2 + B.eval n)

/-- **The node specification from its parts.** -/
theorem nodeSpec_of_parts (Θ : FullParams) (e k : ℕ) (cls : LS (14 + (w + 1))) (S B : Polynomial ℕ)
    (hcls : ClsSpec w Θ cls S B) (BR FR HR SR : RS (14 + (w + 1))) (KB KF KH KS : Polynomial ℕ)
    (hB : PartSpec w Θ e BR (fun t => t = .base ∨ t = .baseFallback) k KB)
    (hF : PartSpec w Θ e FR (fun t => t = .fbFallback) k KF)
    (hH : PartSpec w Θ e HR (fun t => t = .handoff) k KH)
    (hS : PartSpec w Θ e SR (fun t => t = .outOfBand ∨ t = .tame) k KS)
    (n d : ℕ) (hd : 2 * d ≤ n - 1) (hne : (regAdj n d).Nonempty) (c : ℕ) (hc : c ≤ 1) (v : RegNode n)
    (hv : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v) (hU : 0 < Θ.U n d v) :
    Impl ((nodeBody w cls BR FR HR SR).den k 0 (nodeSt (w + 1) n d c v)) (attemptBody (Θ.programs n d) v)
      (Sum.elim (nodeSt (w + 1) n d c) (exitSt (w + 1) n d c)) (KNode S B KB KF KH KS k n : ℝ≥0∞) e := by
  have hdn : d ≤ n := by omega
  obtain ⟨hex, hst, hmb⟩ := hcls n d hd c hc v
  have hsz := size_clsSt_le w Θ n d c hdn hc v
  have hT : ∀ j ≤ 4, ((condC k 0 (.bin .lt (.var (tyR w)) (.const j)) (clsSt w Θ n d c v) +
      2 * opc k (bitsE 0 (.bin .lt (.var (tyR w)) (.const j)) (clsSt w Θ n d c v)) : ℕ) : ℝ≥0∞) ≤
      ((8 * opc k (n * n + 7) : ℕ) : ℝ≥0∞) := fun j hj => by
    exact_mod_cast test_cost_le' w k j hj _ _ hsz
  have hty : ∀ j, (RM.LE.bin .lt (.var (tyR w)) (.const j) : RM.LE (14 + (w + 1))).eval (clsSt w Θ n d c v) =
      (decide (tyCode (Θ.nodeType d v) < j)).toNat := fun j => by
    simp only [LE.eval, BOp.f, clsSt, Function.update_self]
  -- the dispatch, by type
  have hdisp : Impl ((RS.ite (.bin .lt (.var (tyR w)) (.const 2)) BR
      (.ite (.bin .lt (.var (tyR w)) (.const 3)) FR (.ite (.bin .lt (.var (tyR w)) (.const 4)) HR SR))).den k 0
        (clsSt w Θ n d c v)) (attemptBody (Θ.programs n d) v)
      (Sum.elim (nodeSt (w + 1) n d c) (exitSt (w + 1) n d c))
      (((KB.eval n + KF.eval n + KH.eval n + KS.eval n : ℕ) : ℝ≥0∞) + ((24 * opc k (n * n + 7) : ℕ) : ℝ≥0∞)) e := by
    set o := opc k (n * n + 7) with ho
    cases ht : Θ.nodeType d v with
    | base | baseFallback =>
      have h := Impl.ite_pos (q := (RS.ite (.bin .lt (.var (tyR w)) (.const 3)) FR
        (.ite (.bin .lt (.var (tyR w)) (.const 4)) HR SR))) (by rw [hty, ht]; simp [tyCode])
        (hB n d hd hne c hc v hv hU (by simp [ht])) (hT 2 (by norm_num))
      refine h.mono ?_
      have : KB.eval n + 8 * o ≤ KB.eval n + KF.eval n + KH.eval n + KS.eval n + 24 * o := by omega
      exact_mod_cast this
    | fbFallback =>
      have h1 := Impl.ite_pos (p := FR) (q := RS.ite (.bin .lt (.var (tyR w)) (.const 4)) HR SR)
        (by rw [hty, ht]; simp [tyCode]) (hF n d hd hne c hc v hv hU ht) (hT 3 (by norm_num))
      have h := Impl.ite_neg (p := BR) (by rw [hty, ht]; simp [tyCode]) h1 (hT 2 (by norm_num))
      refine h.mono ?_
      have : KF.eval n + 8 * o + 8 * o ≤ KB.eval n + KF.eval n + KH.eval n + KS.eval n + 24 * o := by omega
      exact_mod_cast this
    | handoff =>
      have h2 := Impl.ite_pos (p := HR) (q := SR) (by rw [hty, ht]; simp [tyCode]) (hH n d hd hne c hc v hv hU ht)
        (hT 4 le_rfl)
      have h1 := Impl.ite_neg (p := FR) (by rw [hty, ht]; simp [tyCode]) h2 (hT 3 (by norm_num))
      have h := Impl.ite_neg (p := BR) (by rw [hty, ht]; simp [tyCode]) h1 (hT 2 (by norm_num))
      refine h.mono ?_
      have : KH.eval n + 8 * o + 8 * o + 8 * o ≤ KB.eval n + KF.eval n + KH.eval n + KS.eval n + 24 * o := by omega
      exact_mod_cast this
    | outOfBand | tame =>
      have h2 := Impl.ite_neg (p := HR) (q := SR) (by rw [hty, ht]; simp [tyCode])
        (hS n d hd hne c hc v hv hU (by simp [ht])) (hT 4 le_rfl)
      have h1 := Impl.ite_neg (p := FR) (by rw [hty, ht]; simp [tyCode]) h2 (hT 3 (by norm_num))
      have h := Impl.ite_neg (p := BR) (by rw [hty, ht]; simp [tyCode]) h1 (hT 2 (by norm_num))
      refine h.mono ?_
      have : KS.eval n + 8 * o + 8 * o + 8 * o ≤ KB.eval n + KF.eval n + KH.eval n + KS.eval n + 24 * o := by omega
      exact_mod_cast this
  -- the classification
  have hpt : ∀ G : (Fin (14 + (w + 1)) → ℕ) → ℝ≥0∞,
      ∑' σ, ((RS.det cls).den k 0 (nodeSt (w + 1) n d c v)).dist σ * G σ = G (clsSt w Θ n d c v) := fun G => by
    rw [RS.den, tsum_work, tsum_rpure, hex]
  have hcost : ((RS.det cls).den k 0 (nodeSt (w + 1) n d c v)).cost 0 ≤
      ((S.eval n * opc k (n * n + 2 + B.eval n) : ℕ) : ℝ≥0∞) := by
    rw [RS.cost_det]
    have hb : bitsS 0 cls (nodeSt (w + 1) n d c v) ≤ n * n + 2 + B.eval n := by
      have := msz_le_of _ _ (size_nodeSt_le (w + 1) n d c hdn hc v)
      unfold bitsS; omega
    exact_mod_cast Nat.mul_le_mul hst (opc_mono' hb)
  have h := Impl.pt_bind hpt hcost hdisp
  refine h.mono ?_
  unfold KNode
  have : KB.eval n + KF.eval n + KH.eval n + KS.eval n + 24 * opc k (n * n + 7) +
      S.eval n * opc k (n * n + 2 + B.eval n) ≤ KB.eval n + KF.eval n + KH.eval n + KS.eval n +
      24 * opc k (n * n + 7) + S.eval n * opc k (n * n + 2 + B.eval n) := le_rfl
  exact_mod_cast this

end

end FullParams

end RegularSampling
