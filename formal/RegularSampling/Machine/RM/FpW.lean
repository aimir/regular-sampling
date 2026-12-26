/-
  Certified numerics on the machine: the `F_p` program's weights (layout `HS 96 24`).

  Layout: variables `0–39` and arrays `0–5` are those of `HLCB` (`0 m, 1 2^Q, 2 N, 6 L_q`, array `1` the β*
  iterate `u`); further `42 bW`, `44–48` the exponential's variables (`44` argument, `46` result), `49` a counter;
  array `6` the weights `aW`.
  `wtsP`: `aW_j = expFix Q u_j N` for `j < m` and `bW = expFix Q L_q N` (`wtsP_HT`).
-/
import RegularSampling.Machine.RM.FpPre

namespace RegularSampling

namespace RM

namespace HL

open Num

variable {O L : ℕ}

/-! ### The exponential on the large layout -/

/-- The exponential's variables: argument `44`, `2^Q` in `1`, `N` in `2`, result `46`. -/
def fX : Fin 7 → Fin 96 := ![44, 1, 2, 45, 46, 47, 48]

theorem fX_inj : Function.Injective fX := by decide

def gX : Fin 0 → Fin 24 := Fin.elim0

theorem gX_inj : Function.Injective gX := fun x => x.elim0

/-- `46 := expFix Q (44) N`. -/
def expX : HS 96 24 := expP.rename fX gX

theorem expP_HT {Q z N : ℕ} (hB : expB Q z N < O) :
    HT O L (fun σ : St 7 0 => σ.s 0 = z ∧ σ.s 1 = 2 ^ Q ∧ σ.s 2 = N) expP
      (fun σ => σ.s 4 = expFix Q z N) (180 + N * 412) :=
  HT.of (fun σ _ h => expP_safe Q z N O L σ h.1 h.2.1 h.2.2 hB) (fun σ h => (expP_exec Q z N σ h.1 h.2.1 h.2.2).1)
    (fun σ h => expP_steps Q z N L σ h.1 h.2.1 h.2.2)

theorem expX_HT {Q z N : ℕ} (hB : expB Q z N < O) :
    HT O L (fun τ : St 96 24 => τ.s 44 = z ∧ τ.s 1 = 2 ^ Q ∧ τ.s 2 = N) expX
      (fun τ => τ.s 46 = expFix Q z N) (180 + N * 412) :=
  ((expP_HT (L := L) hB).rename fX_inj gX_inj (R := fun _ => True) (fun _ _ _ => trivial)).conseq
    (fun τ h => ⟨h, trivial⟩) (fun τ h => h.1) le_rfl

theorem expX_wS (x : Fin 96) (hx : x ∉ ({45, 46, 47, 48} : Finset (Fin 96))) : expX.wS x = false := by
  revert x; decide

theorem expX_wA (B : Fin 24) : expX.wA B = false := by revert B; decide

/-! ### The weights -/

/-- `44 := u_j; 46 := expFix Q 44 N; aW_j := 46` (counter `49`). -/
def wBody : HS 96 24 := .seq (.get 44 1 (.v 49)) (.seq expX (.put 6 (.v 49) (.v 46)))

/-- **The weights**: `aW_j` for `j < m`, then `bW = expFix Q L_q N` into `42`. -/
def wtsP : HS 96 24 :=
  .seq (.loop 49 (.v 0) wBody) (.seq (.op 44 .add (.v 6) (.c 0)) (.seq expX (.op 42 .add (.v 46) (.c 0))))

/-- The loop invariant of the weights. -/
def WInv (m Q N Lq : ℕ) (u : ℕ → ℕ) (j : ℕ) (τ : St 96 24) : Prop :=
  τ.s 0 = m ∧ τ.s 1 = 2 ^ Q ∧ τ.s 2 = N ∧ τ.s 6 = Lq ∧ τ.s 49 = j ∧ (∀ i < m, τ.A 1 i = u i) ∧
    ∀ i < j, τ.A 6 i = expFix Q (u i) N

/-- The operation count of the weights. -/
def wtsS (m N L : ℕ) : ℕ := 20 + m * (452 + 24 * L + N * 412) + (340 + N * 412)

/-- **The weights as a triple.** -/
theorem wtsP_HT (hO1 : 1 ≤ O) {m Q N Lq Z : ℕ} {u : ℕ → ℕ} (hu : ∀ i < m, u i ≤ Z) (hLq : Lq ≤ Z) (hN1 : 1 ≤ N)
    (hB : expB Q Z N < O) (hmO : m + 1 < O) (hmL : m ≤ L) :
    HT O L (fun τ => τ.s 0 = m ∧ τ.s 1 = 2 ^ Q ∧ τ.s 2 = N ∧ τ.s 6 = Lq ∧ ∀ i < m, τ.A 1 i = u i) wtsP
      (fun τ => (∀ i < m, τ.A 6 i = expFix Q (u i) N) ∧ τ.s 42 = expFix Q Lq N) (wtsS m N L) := by
  have hBz' : ∀ z ≤ Z, expB Q z N < O := fun z hz => lt_of_le_of_lt (expB_mono hz) hB
  have hBz : ∀ z ≤ Z, expFix Q z N < O := fun z hz => lt_of_le_of_lt (expFix_le_expB Q z N) (hBz' z hz)
  -- the loop body
  have hb : ∀ j < m, HT O L (WInv m Q N Lq u j) wBody
      (fun τ => |τ.s 49 + 1| < O ∧ WInv m Q N Lq u (j + 1) (setS τ 49 (τ.s 49 + 1))) (440 + 24 * L + N * 412) := by
    intro j hj
    have g1 : HT O L (WInv m Q N Lq u j) (.get 44 1 (.v 49) : HS 96 24)
        (fun τ => WInv m Q N Lq u j τ ∧ τ.s 44 = u j) (100 + 12 * L) :=
      HT.get 44 1 trivial fun σ _ hI => by
        obtain ⟨h0, h1, h2, h6, h49, hA1, hA6⟩ := hI
        simp only [Arg.eval_v, h49]
        refine ⟨by positivity, by exact_mod_cast (show j < L by omega), ?_, ?_⟩
        · exact ⟨by simp [setS_s_apply, h0], by simp [setS_s_apply, h1], by simp [setS_s_apply, h2],
            by simp [setS_s_apply, h6], by simp [setS_s_apply, h49], fun i hi => hA1 i hi, fun i hi => hA6 i hi⟩
        · simp only [setS_s_self, Int.toNat_natCast]; exact hA1 j hj
    have g2 := (expX_HT (L := L) (Q := Q) (z := u j) (N := N) (hBz' _ (hu j hj))).frame
      (R := WInv m Q N Lq u j) (fun σ hσ => by
        obtain ⟨h0, h1, h2, h6, h49, hA1, hA6⟩ := hσ
        have fs : ∀ x : Fin 96, x ∈ ({0, 1, 2, 6, 49} : Finset (Fin 96)) → (expX.exec σ).s x = σ.s x :=
          fun x hx => exec_s_frame x expX σ (expX_wS x (by fin_cases hx <;> decide))
        have fA : (expX.exec σ).A = σ.A := funext fun B => exec_A_frame B expX σ (expX_wA B)
        refine ⟨(fs 0 (by decide)).trans h0, (fs 1 (by decide)).trans h1, (fs 2 (by decide)).trans h2,
          (fs 6 (by decide)).trans h6, (fs 49 (by decide)).trans h49, fun i hi => ?_, fun i hi => ?_⟩
        · rw [fA]; exact hA1 i hi
        · rw [fA]; exact hA6 i hi)
    have g3 : HT O L (fun τ => τ.s 46 = expFix Q (u j) N ∧ WInv m Q N Lq u j τ) (.put 6 (.v 49) (.v 46) : HS 96 24)
        (fun τ => |τ.s 49 + 1| < O ∧ WInv m Q N Lq u (j + 1) (setS τ 49 (τ.s 49 + 1))) (160 + 12 * L) :=
      HT.put 6 trivial trivial fun σ _ ⟨h46, hI⟩ => by
        obtain ⟨h0, h1, h2, h6, h49, hA1, hA6⟩ := hI
        simp only [Arg.eval_v, h49, h46, setA_s]
        refine ⟨by positivity, by exact_mod_cast (show j < L by omega), ?_, ?_⟩
        · rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]; exact abs_natCast_lt (by omega)
        · refine ⟨by simp [setS_s_apply, h0], by simp [setS_s_apply, h1], by simp [setS_s_apply, h2],
            by simp [setS_s_apply, h6], by simp, fun i hi => ?_, fun i hi => ?_⟩
          · simp only [setS_A, setA_A, Int.toNat_natCast]
            rw [if_neg (by simp)]; exact hA1 i hi
          · simp only [setS_A, setA_A, Int.toNat_natCast]
            by_cases hij : i = j
            · subst hij; simp
            · rw [if_neg (by simp [hij])]; exact hA6 i (by omega)
    refine ((HT.seq hO1 g1 (HT.seq hO1 (g2.pre fun τ h => ⟨⟨h.2, h.1.2.1, h.1.2.2.1⟩, h.1⟩) g3)).weaken
      (by omega))
  -- the loop
  have hL : HT O L (fun τ => τ.s 0 = m ∧ τ.s 1 = 2 ^ Q ∧ τ.s 2 = N ∧ τ.s 6 = Lq ∧ ∀ i < m, τ.A 1 i = u i)
      (.loop 49 (.v 0) wBody) (WInv m Q N Lq u m) (20 + m * (440 + 24 * L + N * 412 + 12)) :=
    HT.loop hO1 49 (.v 0) wBody m _ (WInv m Q N Lq u) (fun σ _ ⟨h0, h1, h2, h6, hA1⟩ => by
      simp only [Arg.eval_v, setS_s_apply, show (0 : Fin 96) ≠ 49 by decide, if_false, h0, Int.toNat_natCast]
      refine ⟨abs_natCast_lt (by omega), trivial, ?_⟩
      exact ⟨by simp [setS_s_apply, h0], by simp [setS_s_apply, h1], by simp [setS_s_apply, h2],
        by simp [setS_s_apply, h6], by simp [setS_s_apply], fun i hi => hA1 i hi, fun i hi => absurd hi (by omega)⟩)
      hb (fun τ h => h)
  -- `bW`
  have hW : HT O L (WInv m Q N Lq u m) (.seq (.op 44 .add (.v 6) (.c 0)) (.seq expX (.op 42 .add (.v 46) (.c 0))))
      (fun τ => (∀ i < m, τ.A 6 i = expFix Q (u i) N) ∧ τ.s 42 = expFix Q Lq N) (340 + N * 412) := by
    have k1 : HT O L (WInv m Q N Lq u m) (.op 44 .add (.v 6) (.c 0) : HS 96 24)
        (fun τ => (τ.s 44 = Lq ∧ τ.s 1 = 2 ^ Q ∧ τ.s 2 = N) ∧ ∀ i < m, τ.A 6 i = expFix Q (u i) N) 80 :=
      HT.op 44 .add trivial (Arg.ok_c (by simp; omega)) fun σ _ ⟨h0, h1, h2, h6, h49, hA1, hA6⟩ => by
        simp only [Arg.eval_v, Arg.eval_c, Op.f, h6, add_zero]
        refine ⟨abs_natCast_lt (lt_of_le_of_lt (hLq.trans ((Nat.le_succ Z).trans (le_expB Q Z N hN1))) hB),
          by decide, ⟨by simp, by simp [setS_s_apply, h1], by simp [setS_s_apply, h2]⟩, fun i hi => hA6 i hi⟩
    have k2 := (expX_HT (L := L) (Q := Q) (z := Lq) (N := N) (hBz' _ hLq)).frame
      (R := fun τ => ∀ i < m, τ.A 6 i = expFix Q (u i) N)
      (fun σ hσ i hi => by rw [exec_A_frame 6 expX σ (expX_wA 6)]; exact hσ i hi)
    have k3 : HT O L (fun τ => τ.s 46 = expFix Q Lq N ∧ ∀ i < m, τ.A 6 i = expFix Q (u i) N)
        (.op 42 .add (.v 46) (.c 0) : HS 96 24)
        (fun τ => (∀ i < m, τ.A 6 i = expFix Q (u i) N) ∧ τ.s 42 = expFix Q Lq N) 80 :=
      HT.op 42 .add trivial (Arg.ok_c (by simp; omega)) fun σ _ ⟨h46, hA6⟩ => by
        simp only [Arg.eval_v, Arg.eval_c, Op.f, h46, add_zero]
        exact ⟨abs_natCast_lt (hBz _ hLq), by decide, fun i hi => hA6 i hi, by simp⟩
    exact (HT.seq hO1 k1 (HT.seq hO1 k2 k3)).weaken (by omega)
  exact (HT.seq hO1 hL hW).weaken (by unfold wtsS; nlinarith)

end HL

end RM

end RegularSampling
