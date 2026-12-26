/-
  Certified numerics on the machine: the `F_p` program's first stage.

  On the layout of `HLCB` (`HS 40 6`): read the node (`parseP`), set the β* precision `j' = p + p₀ m + c₁`
  (`setJ`), compute the parameters (`parP`) and run the β* iteration (`betaC`). At precision `j'` the working
  precision of `F_p` is `cbP m j' = j' + m + 6`, i.e. `FpAlg` with `L = p₀ m + c₁ + m + 6` (`fpPre40_HT`).
-/
import RegularSampling.Machine.RM.HLCoin
import RegularSampling.Machine.RM.HLWP

namespace RegularSampling

namespace RM

namespace HL

open Num FullParams

/-- `37 := 37 + p₀ m + c₁`. -/
def setJ (c₁ p₀ : ℕ) : HS 40 6 :=
  .seq (.op 38 .mul (.c p₀) (.v 0)) (.seq (.op 37 .add (.v 37) (.v 38)) (.op 37 .add (.v 37) (.c c₁)))

/-- **The first stage**: node, precision, parameters, β*. -/
def fpPre40 (c₀ c₁ p₀ : ℕ) : HS 40 6 := .seq parseP (.seq (setJ c₁ p₀) (.seq (parP c₀) betaC))

/-- The β* precision of the `F_p` program. -/
def fpJ (c₁ p₀ m p : ℕ) : ℕ := p + p₀ * m + c₁

theorem setJ_HT {O L c₁ p₀ m p : ℕ} (hO : 1 ≤ O) (h : p + p₀ * m + c₁ + p₀ < O) :
    HT O L (fun τ => τ.s 0 = m ∧ τ.s 37 = p) (setJ c₁ p₀) (fun τ => τ.s 37 = fpJ c₁ p₀ m p) 240 := by
  refine HT.of_wp hO fun σ hg ⟨h0, h37⟩ => ⟨?_, by simp [setJ]⟩
  unfold setJ
  hl_wp
  rw [h0, h37]
  have hpm : p₀ * m ≤ p + p₀ * m + c₁ := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact abs_natCast_lt (by omega)
  · rw [← Nat.cast_mul]; exact abs_natCast_lt (by omega)
  · rw [← Nat.cast_mul, ← Nat.cast_add]; exact abs_natCast_lt (by omega)
  · exact abs_natCast_lt (by omega)
  · refine ⟨?_, ?_⟩
    · rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]; exact abs_natCast_lt (by omega)
    · unfold fpJ; push_cast; ring

/-- The side conditions of the first stage. -/
structure PreOK (c₀ c₁ p₀ n d E A u p O L : ℕ) : Prop where
  pOK : ParseOK n d E A u O L
  hJ : p + p₀ * mOf E n + c₁ + p₀ < O
  rOK : ParOK c₀ (mOf E n) (fpJ c₁ p₀ (mOf E n) p) O
  bOK : BetaOK (coinP c₀ E n (fpJ c₁ p₀ (mOf E n) p)) (mOf E n) n O L
  hT : coinT c₀ E n (fpJ c₁ p₀ (mOf E n) p) < O
  hdn : d ≤ n

/-- The state after the first stage. -/
structure PreOut (c₀ c₁ p₀ n d E A p : ℕ) (τ : St 40 6) : Prop where
  hm : τ.s 0 = mOf E n
  hQ : τ.s 1 = 2 ^ (coinP c₀ E n (fpJ c₁ p₀ (mOf E n) p)).Q
  hN : τ.s 2 = (coinP c₀ E n (fpJ c₁ p₀ (mOf E n) p)).N
  hW : τ.s 3 = (coinP c₀ E n (fpJ c₁ p₀ (mOf E n) p)).W
  hH : τ.s 4 = 2 ^ (coinP c₀ E n (fpJ c₁ p₀ (mOf E n) p)).W
  hL : τ.s 6 = (coinP c₀ E n (fpJ c₁ p₀ (mOf E n) p)).Lq
  hJ : τ.s 37 = fpJ c₁ p₀ (mOf E n) p
  hy : ∀ i (hi : i < mOf E n), τ.A 0 i = yOf n d E A ⟨i, hi⟩
  hu : ∀ i (hi : i < mOf E n), τ.A 1 i =
    iterT (coinP c₀ E n (fpJ c₁ p₀ (mOf E n) p)) (yOf n d E A) (coinT c₀ E n (fpJ c₁ p₀ (mOf E n) p)) ⟨i, hi⟩

/-- The operation count of the first stage. -/
def preS (c₀ c₁ p₀ n E p L : ℕ) : ℕ :=
  parseS L n + (240 + (parS c₀ (mOf E n) (fpJ c₁ p₀ (mOf E n) p) +
    betaS (coinP c₀ E n (fpJ c₁ p₀ (mOf E n) p)) (mOf E n) L (coinT c₀ E n (fpJ c₁ p₀ (mOf E n) p))))

/-- **The first stage as a triple.** -/
theorem fpPre40_HT {c₀ c₁ p₀ n d E A u p O L : ℕ} (B : PreOK c₀ c₁ p₀ n d E A u p O L) :
    HT O L (fun τ => PIn n d E A u τ ∧ τ.s 37 = p) (fpPre40 c₀ c₁ p₀) (PreOut c₀ c₁ p₀ n d E A p)
      (preS c₀ c₁ p₀ n E p L) := by
  have hO1 : 1 ≤ O := B.pOK.O1
  set m := mOf E n with hm
  set y := yOf n d E A with hy
  set j' := fpJ c₁ p₀ m p with hj'
  set P := coinP c₀ E n j' with hP
  set T := coinT c₀ E n j' with hT
  -- 1. the node reader, framing `37`
  have h1 := (parseP_HT (L := L) B.pOK).frame (R := fun τ => τ.s 37 = p)
    (fun σ hσ => (exec_s_frame 37 parseP σ (by decide)).trans hσ)
  -- 2. the precision, framing `0` and array `0`
  have hwJ : ∀ x, (setJ c₁ p₀).wS x = (setJ 0 0).wS x := fun x => rfl
  have hwJA : ∀ B, (setJ c₁ p₀).wA B = (setJ 0 0).wA B := fun B => rfl
  have h2 := (setJ_HT (L := L) (c₁ := c₁) (p₀ := p₀) (m := m) (p := p) hO1 B.hJ).frame
    (R := fun τ => τ.s 0 = m ∧ ∀ q < m, τ.A 0 q = rdY n d E A (resR E n q))
    (fun σ hσ => ⟨(exec_s_frame 0 (setJ c₁ p₀) σ (by rw [hwJ]; decide)).trans hσ.1, fun q hq => by
      rw [exec_A_frame 0 (setJ c₁ p₀) σ (by rw [hwJA]; decide)]; exact hσ.2 q hq⟩)
  -- 3. the parameters, framing `37` and array `0`
  have hw : ∀ x, (parP c₀).wS x = (parP 0).wS x := fun x => rfl
  have hwA : ∀ B, (parP c₀).wA B = (parP 0).wA B := fun B => rfl
  have h3 := (parP_HT (L := L) B.rOK).frame
    (R := fun τ => τ.s 37 = j' ∧ ∀ q < m, τ.A 0 q = rdY n d E A (resR E n q))
    (fun σ hσ => ⟨(exec_s_frame 37 (parP c₀) σ (by rw [hw]; decide)).trans hσ.1, fun q hq => by
      rw [exec_A_frame 0 (parP c₀) σ (by rw [hwA]; decide)]; exact hσ.2 q hq⟩)
  -- 4. β*, renamed, framing `6` and `37`
  have h4 := ((betaP_HT (L := L) P y T B.bOK B.hT (fun q => (rdY_le _ _ _ _ _).trans B.hdn)).rename fB_inj gB_inj
    (R := fun _ => True) (fun _ _ _ => trivial)).frame (R := fun τ => τ.s 6 = P.Lq ∧ τ.s 37 = j')
    (fun σ hσ => ⟨(exec_s_frame 6 betaC σ (by decide)).trans hσ.1,
      (exec_s_frame 37 betaC σ (by decide)).trans hσ.2⟩)
  refine (HT.seq hO1 (h1.pre fun τ h => ⟨h.1, h.2⟩) (HT.seq hO1 (h2.pre fun τ h => ?_)
    (HT.seq hO1 (h3.pre fun τ h => ?_) (h4.pre fun τ h => ?_)))).post fun τ h => ?_
  · obtain ⟨⟨-, h0, hyA, -, -⟩, h37⟩ := h
    exact ⟨⟨h0, h37⟩, h0, hyA⟩
  · obtain ⟨h37, h0, hyA⟩ := h
    exact ⟨⟨h0, h37⟩, h37, hyA⟩
  · obtain ⟨hpar, h37, hyA⟩ := h
    exact ⟨⟨⟨hpar.h0, hpar.hQ, hpar.hN, hpar.hW, hpar.hH, hpar.hL, hpar.hT, fun i hi => hyA i hi⟩, trivial⟩,
      hpar.hL, h37⟩
  · obtain ⟨⟨⟨hrd, hu⟩, -⟩, h6, h37⟩ := h
    exact ⟨hrd.hm, hrd.hQ, hrd.hN, hrd.hW, hrd.hH, h6, h37, fun i hi => hrd.hy i hi, fun i hi => hu i hi⟩

end HL

end RM

end RegularSampling
