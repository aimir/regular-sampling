/-
  Certified numerics on the machine: the parent's block (layout `HS 96 24`).

  `vBlk` runs the `F_p` program, reads the node again (the reader's outputs: positions, degrees, candidates and the
  residual vertices), then the `q` block (`FpQ`) on the weights left by `F_p`, and the `K_m` block (`FpK`):
  `F_p ≈ (69)/(66)`, `q ≈ (53)/(54)`, `K_m = (55)/(56)` (`vBlk_HT`).
-/
import RegularSampling.Machine.RM.FpK
import RegularSampling.Machine.RM.FpProg

namespace RegularSampling

namespace RM

namespace HL

open Num Finset FullParams Comp

/-! ### The node reader, with the residual vertices -/

theorem parseP_exec5 {n d E A u : ℕ} (τ : St 40 6) (h : PIn n d E A u τ) :
    PIn n d E A u (parseP.exec τ) ∧ (parseP.exec τ).s 0 = (resL E n).length ∧
      (∀ q (hq : q < (resL E n).length), (parseP.exec τ).A 5 q = (resL E n)[q]) ∧
      (∀ q < (resL E n).length, (parseP.exec τ).A 0 q = rdY n d E A (resR E n q)) ∧
      (parseP.exec τ).s 24 = (clL n d E A u).length ∧
      ∀ i (hi : i < (clL n d E A u).length), (parseP.exec τ).A 3 i = (clL n d E A u)[i] := by
  obtain ⟨h1, h10, h15⟩ := resB_exec τ h
  obtain ⟨h2, h20, h25, h2y⟩ := degB_exec _ h1 h10 h15
  have h3 := clB_exec _ h2 h20 h25 h2y
  obtain ⟨hin, -, h0, h5, hy, h24, hA3⟩ := h3
  exact ⟨hin, h0, h5, hy, h24, hA3⟩

/-- The reader's outputs. -/
def POut (n d E A u : ℕ) (τ : St 40 6) : Prop :=
  PIn n d E A u τ ∧ τ.s 0 = (resL E n).length ∧
    (∀ q (hq : q < (resL E n).length), τ.A 5 q = (resL E n)[q]) ∧
    (∀ q < (resL E n).length, τ.A 0 q = rdY n d E A (resR E n q)) ∧
    τ.s 24 = (clL n d E A u).length ∧ ∀ i (hi : i < (clL n d E A u).length), τ.A 3 i = (clL n d E A u)[i]

theorem parseP_HT5 {n d E A u O L : ℕ} (B : ParseOK n d E A u O L) :
    HT O L (PIn n d E A u) parseP (POut n d E A u) (parseS L n) :=
  HT.of (fun τ hg h => parseP_safe B τ hg h) (fun τ h => parseP_exec5 τ h) (fun τ h => parseP_steps L τ h)

/-! ### Write sets -/

theorem fpProg_ws (c₀ c₁ p₀ ℓ₀ r₀ : ℕ) :
    ∀ x ∈ ({25, 26, 32, 33, 34, 35, 36} : Finset (Fin 96)), (fpProg c₀ c₁ p₀ ℓ₀ r₀).wS x = false := by
  intro x hx
  rw [show (fpProg c₀ c₁ p₀ ℓ₀ r₀).wS x = (fpProg 0 0 0 0 0).wS x from rfl]
  revert x; decide

/-! ### The block -/

/-- **The parent's block**: `F_p`, the reader again, `q`, `K_m`. -/
def vBlk (c₀ c₁ p₀ ℓ₀ r₀ a b m₁ : ℕ) : HS 96 24 :=
  .seq (fpProg c₀ c₁ p₀ ℓ₀ r₀) (.seq (parseP.rename fL gL) (.seq qProg (kProg a b m₁)))

/-- The operation count of the parent's block. -/
def vS (I : FpIn) (K L Kq Kk a b m₁ : ℕ) : ℕ := fpS I K L + (parseS L I.n + (qblS Kq L + kS a b m₁ Kk L))

theorem push_out_s {τ : St 96 24} {σ : St 40 6} {x : Fin 96} (hx : 40 ≤ x.val) :
    (push fL gL τ σ).s x = τ.s x :=
  push_s_out τ σ fun y h => by have := congrArg Fin.val h; simp [fL] at this; omega

theorem push_out_A {τ : St 96 24} {σ : St 40 6} {B : Fin 24} (hB : 6 ≤ B.val) :
    (push fL gL τ σ).A B = τ.A B :=
  push_A_out τ σ fun y h => by have := congrArg Fin.val h; simp [gL] at this; omega

/-- **The parent's block** writes `F_p ≈ (69)/(66)`, `q ≈ (53)/(54)` and `K_m = (55)/(56)`. -/
theorem vBlk_HT {I : FpIn} {O L K : ℕ} {μ : FpMu} {Zw Ew Bd : ℕ} {Bn : ℤ} (hO1 : 1 ≤ O)
    (H : FpOK I O L K μ Zw Ew Bd Bn) {S Kq μq : ℕ} (BP : ParseOK I.n I.d I.E I.A I.u O L)
    (BQ : QB (clL I.n I.d I.E I.A I.u) (resR I.E I.n) I.w S Kq μq L) (OQ : QO Kq μq O)
    {a b m₁ Kk μk : ℕ} (BK : KB a b m₁ I.m Kk μk) (hON : (2 : ℤ) ^ (μk * (kNE a b m₁).WA Kk) < O)
    (hOD : (2 : ℤ) ^ (μk * (kDE a b m₁).WA Kk) < O) :
    HT O L (fun τ => (PIn I.n I.d I.E I.A I.u (pull fL gL τ) ∧ τ.s 37 = I.p) ∧ τ.s 26 = S)
      (vBlk I.c₀ I.c₁ I.p₀ I.ℓ₀ I.r₀ a b m₁)
      (fun τ => τ.s 69 = (I.Fn : ℤ) ∧ τ.s 66 = (I.Fd : ℤ) ∧
        τ.s 53 = (qNv (clL I.n I.d I.E I.A I.u) (resR I.E I.n) I.w S : ℤ) ∧
        τ.s 54 = (qDv (clL I.n I.d I.E I.A I.u) (resR I.E I.n) I.w S : ℤ) ∧
        τ.s 55 = kN a b m₁ I.m ∧ τ.s 56 = kD a b m₁ I.m) (vS I K L Kq Kk a b m₁) := by
  set cl := clL I.n I.d I.E I.A I.u
  -- 1. `F_p`, framing `S` and the node's input
  have t1 := (fpProg_HT hO1 H).frame (R := fun τ => τ.s 26 = S ∧ PIn I.n I.d I.E I.A I.u (pull fL gL τ))
    (fun σ ⟨h26, hin⟩ => ⟨(exec_s_frame 26 _ σ (fpProg_ws _ _ _ _ _ 26 (by decide))).trans h26,
      hin.of_frame fun x hx =>
        exec_s_frame (fL x) (fpProg I.c₀ I.c₁ I.p₀ I.ℓ₀ I.r₀) σ (fpProg_ws _ _ _ _ _ (fL x)
          (by fin_cases hx <;> decide))⟩)
  -- 2. the reader, framing `S` inside and the weights and `F_p` outside
  have t2 := ((parseP_HT5 (L := L) BP).frame (R := fun σ : St 40 6 => σ.s 26 = S)
    (fun σ h => (exec_s_frame 26 parseP σ (by decide)).trans h)).rename fL_inj gL_inj
    (R := fun τ => I.CW τ ∧ τ.s 69 = (I.Fn : ℤ) ∧ τ.s 66 = (I.Fd : ℤ))
    (fun τ σ ⟨⟨h42, h6⟩, h69, h66⟩ => ⟨⟨(push_out_s (by decide)).trans h42, fun i hi => by
      rw [push_out_A (by decide)]; exact h6 i hi⟩, (push_out_s (by decide)).trans h69,
      (push_out_s (by decide)).trans h66⟩)
  -- 3. the `q` block
  set R3 : St 96 24 → Prop := fun τ => (τ.s 69 = (I.Fn : ℤ) ∧ τ.s 66 = (I.Fd : ℤ) ∧ τ.s 0 = I.m) ∧
    QCtx cl (resR I.E I.n) I.w S τ with hR3
  have hR3s : VStable {25, 50, 51, 52, 53, 54} R3 := fun σ τ h hs hA => by
    have e : ∀ y : Fin 96, y.val < 76 → y.val ∉ ({25, 50, 51, 52, 53, 54} : Finset ℕ) → τ.s y = σ.s y := hs
    obtain ⟨⟨h69, h66, h0⟩, C⟩ := h
    exact ⟨⟨(e 69 (by decide) (by decide)).trans h69, (e 66 (by decide) (by decide)).trans h66,
      (e 0 (by decide) (by decide)).trans h0⟩, ⟨(e 24 (by decide) (by decide)).trans C.h24,
      (e 26 (by decide) (by decide)).trans C.h26, fun j hj => by rw [hA]; exact C.hA3 j hj,
      fun c hc => by rw [hA]; exact C.hA5 c hc, fun c hc => by rw [hA]; exact C.hA6 c hc⟩⟩
  have t3 := qProg_HT hO1 BQ OQ hR3s (fun σ h => h.2)
  -- 4. the `K_m` block
  set R4 : St 96 24 → Prop := fun τ => (τ.s 69 = (I.Fn : ℤ) ∧ τ.s 66 = (I.Fd : ℤ) ∧ τ.s 0 = I.m) ∧
    τ.s 53 = (qNv cl (resR I.E I.n) I.w S : ℤ) ∧ τ.s 54 = (qDv cl (resR I.E I.n) I.w S : ℤ) with hR4
  have hR4s : VStable {55, 56} R4 := fun σ τ h hs hA => by
    have e : ∀ y : Fin 96, y.val < 76 → y.val ∉ ({55, 56} : Finset ℕ) → τ.s y = σ.s y := hs
    obtain ⟨⟨h69, h66, h0⟩, h53, h54⟩ := h
    exact ⟨⟨(e 69 (by decide) (by decide)).trans h69, (e 66 (by decide) (by decide)).trans h66,
      (e 0 (by decide) (by decide)).trans h0⟩, (e 53 (by decide) (by decide)).trans h53,
      (e 54 (by decide) (by decide)).trans h54⟩
  have t4 := kProg_HT a b m₁ (L := L) hO1 BK hON hOD hR4s (fun σ h => h.1.2.2)
  -- the chain
  have c34 := HT.seq hO1 t3 (t4.pre fun σ h => ⟨h.1.1, h.2⟩)
  have c234 := HT.seq hO1 t2 (c34.pre fun τ h => by
    obtain ⟨⟨⟨hin, h0, h5, hy, h24, h3⟩, h26⟩, ⟨-, h6⟩, h69, h66⟩ := h
    refine ⟨⟨h69, h66, h0⟩, ⟨h24, h26, fun j hj => ?_, fun c hc => ?_, fun c hc => ?_⟩⟩
    · show (pull fL gL τ).A 3 j = _
      rw [h3 j hj, List.getD_eq_getElem _ _ hj]
    · have hcm : c < (resL I.E I.n).length := mem_clL_lt hc
      show (pull fL gL τ).A 5 c = _
      rw [h5 c hcm, resR, List.getD_eq_getElem _ _ hcm]
    · exact h6 c (mem_clL_lt hc))
  have c1234 := HT.seq hO1 t1 (c234.pre fun τ h => by
    obtain ⟨⟨⟨-, hcw⟩, h69, h66⟩, h26, hin⟩ := h
    exact ⟨⟨hin, h26⟩, hcw, h69, h66⟩)
  exact (c1234.pre fun τ h => ⟨h.1, h.2, h.1.1⟩).post fun τ h => by
    obtain ⟨⟨⟨h69, h66, -⟩, h53, h54⟩, h55, h56⟩ := h
    exact ⟨h69, h66, h53, h54, h55, h56⟩

/-! ### The child's blocks -/

/-- **The formula child's block**: `F_p`, `K_m`. -/
def cBlk (c₀ c₁ p₀ ℓ₀ r₀ a b m₁ : ℕ) : HS 96 24 := .seq (fpProg c₀ c₁ p₀ ℓ₀ r₀) (kProg a b m₁)

theorem cBlk_HT {I : FpIn} {O L K : ℕ} {μ : FpMu} {Zw Ew Bd : ℕ} {Bn : ℤ} (hO1 : 1 ≤ O)
    (H : FpOK I O L K μ Zw Ew Bd Bn) {a b m₁ Kk μk : ℕ} (BK : KB a b m₁ I.m Kk μk)
    (hON : (2 : ℤ) ^ (μk * (kNE a b m₁).WA Kk) < O) (hOD : (2 : ℤ) ^ (μk * (kDE a b m₁).WA Kk) < O) :
    HT O L (fun τ => PIn I.n I.d I.E I.A I.u (pull fL gL τ) ∧ τ.s 37 = I.p) (cBlk I.c₀ I.c₁ I.p₀ I.ℓ₀ I.r₀ a b m₁)
      (fun τ => τ.s 69 = (I.Fn : ℤ) ∧ τ.s 66 = (I.Fd : ℤ) ∧ τ.s 55 = kN a b m₁ I.m ∧ τ.s 56 = kD a b m₁ I.m)
      (fpS I K L + kS a b m₁ Kk L) := by
  have t1 := fpProg_HT hO1 H
  set R : St 96 24 → Prop := fun τ => τ.s 69 = (I.Fn : ℤ) ∧ τ.s 66 = (I.Fd : ℤ) ∧ τ.s 0 = I.m
  have hR : VStable {55, 56} R := fun σ τ h hs _ => by
    have e : ∀ y : Fin 96, y.val < 76 → y.val ∉ ({55, 56} : Finset ℕ) → τ.s y = σ.s y := hs
    exact ⟨(e 69 (by decide) (by decide)).trans h.1, (e 66 (by decide) (by decide)).trans h.2.1,
      (e 0 (by decide) (by decide)).trans h.2.2⟩
  have t2 := kProg_HT a b m₁ (L := L) hO1 BK hON hOD hR (fun σ h => h.2.2)
  exact (HT.seq hO1 t1 (t2.pre fun τ h => ⟨h.2.1, h.2.2, h.1.1.1⟩)).post fun τ h =>
    ⟨h.1.1, h.1.2.1, h.2.1, h.2.2⟩

/-- **The switching child's block**: the reader, `c_FB` and `c_FB′`. -/
def hBlk : HS 96 24 := .seq (parseP.rename fL gL) fbProg

theorem hBlk_HT {n d E A u O L K μ : ℕ} (hO1 : 1 ≤ O) (BP : ParseOK n d E A u O L)
    (B : FBB (resL E n).length (fun p => rdY n d E A (resR E n p)) K μ L) (HO : FBO K μ O) :
    HT O L (fun τ => PIn n d E A u (pull fL gL τ)) hBlk
      (fun τ => τ.s 49 = fbN (resL E n).length (fun p => rdY n d E A (resR E n p)) ∧
        τ.s 50 = fbD (resL E n).length (fun p => rdY n d E A (resR E n p)) ∧
        τ.s 51 = fbNp (resL E n).length (fun p => rdY n d E A (resR E n p)) ∧
        τ.s 52 = fbDp (resL E n).length (fun p => rdY n d E A (resR E n p)))
      (parseS L n + fbCS K L) := by
  have t1 := (parseP_HT5 (L := L) BP).rename fL_inj gL_inj (R := fun _ => True) (fun _ _ _ => trivial)
  set ys : ℕ → ℕ := fun p => rdY n d E A (resR E n p)
  have hR : VStable (Ico 40 53) (FBCtx (resL E n).length ys) := fun σ τ h hs hA =>
    ⟨(hs 0 (by decide) (by simp)).trans h.h0, fun p hp => by rw [hA]; exact h.hA p hp⟩
  have t2 := fbProg_HT hO1 B HO hR (fun σ h => h)
  exact (HT.seq hO1 (t1.pre fun τ h => ⟨h, trivial⟩) (t2.pre fun τ h => ⟨h.1.2.1, fun p hp => h.1.2.2.2.1 p hp⟩)).post
    fun τ h => h.2

end HL

end RM

end RegularSampling
