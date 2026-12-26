/-
  Certified numerics on the machine: the final fraction of `F_p` (layout `HS 96 24`).

  From `Mn, Md` (`64, 65`), `En, Ed` (`67, 68`), `Vn, Vd` (`72, 73`) and `P₀ = p + 10` (`58`), with the root's round
  count `Bc` in `75`: `S = Vn Vd 4^{P₀}` (`74`), `⌊√S⌋` (`62`, `sqrtP`), the numerator `2 Mn En (Vd 2^{P₀})` (`69`) and
  the denominator `Md Ed ⌊√S⌋` (`66`) — the fraction of `fpMach_lerr` (`finP_HT`).
-/
import RegularSampling.Machine.RM.FpMtil

namespace RegularSampling

namespace RM

namespace HL

open Num Finset

/-! ### Expressions -/

/-- `S = Vn Vd 4^{P₀}`. -/
def sE : E := qm (qm (qv 72) (qv 73)) (qP (qv 58) (qc 4))
/-- The numerator `2 Mn En (Vd 2^{P₀})`. -/
def fnE : E := qm (qm (qm (qc 2) (qv 64)) (qv 67)) (qm (qv 73) (qP (qv 58) (qc 2)))
/-- The denominator `Md Ed ⌊√S⌋`. -/
def fdE : E := qm (qm (qv 65) (qv 68)) (qv 62)

/-- The inputs of the final block. -/
structure FinCtx (Mn Md En Ed Vn Vd P0 Bc : ℕ) (σ : St 96 24) : Prop where
  h64 : σ.s 64 = Mn
  h65 : σ.s 65 = Md
  h67 : σ.s 67 = En
  h68 : σ.s 68 = Ed
  h72 : σ.s 72 = Vn
  h73 : σ.s 73 = Vd
  h58 : σ.s 58 = P0
  h75 : σ.s 75 = Bc

/-- The size hypotheses of the final block. -/
structure FinB (Mn Md En Ed Vn Vd P0 Bc K μ : ℕ) : Prop where
  hμ1 : 1 ≤ μ
  hKμ : K ≤ 2 ^ μ
  hPK : P0 ≤ K
  hM : Mn ≤ 2 ^ μ ∧ Md ≤ 2 ^ μ
  hE : En ≤ 2 ^ μ ∧ Ed ≤ 2 ^ μ
  hV : Vn ≤ 2 ^ μ ∧ Vd ≤ 2 ^ μ
  hc : 4 ≤ 2 ^ μ
  sq : SqB (Vn * Vd * 4 ^ P0) Bc K μ

theorem fin_chk : sE.gv 76 = true ∧ sE.lc 0 = true ∧ 76 + sE.dep ≤ 96 ∧ sE.ni = true ∧
    fnE.gv 76 = true ∧ fnE.lc 0 = true ∧ 76 + fnE.dep ≤ 96 ∧ fnE.ni = true ∧
    fdE.gv 76 = true ∧ fdE.lc 0 = true ∧ 76 + fdE.dep ≤ 96 ∧ fdE.ni = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩ <;>
  simp [sE, fnE, fdE, qc, qP, qv, qm, Ex.dep]

/-- The bounds on `O` for the final block. -/
structure FinO (K μ O : ℕ) : Prop where
  hs : (2 : ℤ) ^ (μ * sE.WA K) < O
  hn : (2 : ℤ) ^ (μ * fnE.WA K) < O
  hd : (2 : ℤ) ^ (μ * fdE.WA K) < O
  sq : SqO K μ O

/-- **The final block.** -/
def finP : HS 96 24 := .seq (asgP 74 76 sE) (.seq sqrtP (.seq (asgP 69 76 fnE) (asgP 66 76 fdE)))

/-- The operation count of the final block. -/
def finS (Bc K L : ℕ) : ℕ := (sE.cb K L + 80) + (sqS Bc K L + ((fnE.cb K L + 80) + (fdE.cb K L + 80)))

/-- **The final block** writes the numerator (`69`) and the denominator (`66`) of `fpMach_lerr`. -/
theorem finP_HT {O : ℕ} (hO1 : 1 ≤ O) {Mn Md En Ed Vn Vd P0 Bc K μ L : ℕ} (B : FinB Mn Md En Ed Vn Vd P0 Bc K μ)
    (HO : FinO K μ O) {R : St 96 24 → Prop} (hR : VStable {60, 61, 62, 66, 69, 74} R)
    (hRv : ∀ σ, R σ → FinCtx Mn Md En Ed Vn Vd P0 Bc σ) :
    HT O L R finP (fun σ => R σ ∧ σ.s 69 = ((2 * Mn * En * (Vd * 2 ^ P0) : ℕ) : ℤ) ∧
      σ.s 66 = ((Md * Ed * Nat.sqrt (Vn * Vd * 4 ^ P0) : ℕ) : ℤ)) (finS Bc K L) := by
  obtain ⟨sg, sl, sd, sn, ng, nl, nd, nn, dg, dl, dd, dn⟩ := fin_chk
  have l2 : |(2 : ℤ)| ≤ 2 ^ μ := by rw [abs_two]; have := B.hc; exact_mod_cast (show 2 ≤ 2 ^ μ by omega)
  have l4 : |(4 : ℤ)| ≤ 2 ^ μ := by rw [abs_of_pos (by norm_num)]; exact_mod_cast B.hc
  have hPμ : P0 ≤ 2 ^ μ := le_trans B.hPK B.hKμ
  have a1 : HT O L R (asgP 74 76 sE) (fun τ => R τ ∧ τ.s 74 = ((Vn * Vd * 4 ^ P0 : ℕ) : ℤ)) (sE.cb K L + 80) :=
    asg_HT hO1 76 K 76 74 sE R R _ sg sl le_rfl sd
      (fun σ h => by
        have C := hRv σ h
        have sdd : sE.Sd L K μ [] σ := by
          simp only [sE, Sd_qm, Sd_qP, Sd_qv, Sd_qc, ev_qv, C.h72, C.h73, C.h58, Int.toNat_natCast]
          exact ⟨⟨leaf_nat B.hV.1, leaf_nat B.hV.2⟩, leaf_nat hPμ, B.hPK, fun _ _ => l4⟩
        refine ⟨Ex.ok_of_sdW sn B.hμ1 (Ex.envB0 μ) B.hKμ sdd (Ex.envZ0 μ) HO.hs, ?_, h⟩
        simp only [sE, ev_qm, ev_qP, ev_qv, ev_qc, C.h72, C.h73, C.h58, Int.toNat_natCast, prod_const, card_range]
        push_cast; ring)
      (hR.asg 74 (by simp))
  have a2 := sqrtP_HT (L := L) hO1 B.sq HO.sq (R := fun τ => R τ ∧ τ.s 74 = ((Vn * Vd * 4 ^ P0 : ℕ) : ℤ))
    (fun σ τ h hs hA => ⟨hR σ τ h.1 (fun y hy hw => hs y hy (fun h' => hw (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h' ⊢; omega))) hA,
      (hs 74 (by decide) (by decide)).trans h.2⟩)
    (fun σ h => ⟨h.2, (hRv σ h.1).h75⟩)
  have a3 : HT O L (fun τ => (R τ ∧ τ.s 74 = ((Vn * Vd * 4 ^ P0 : ℕ) : ℤ)) ∧
        τ.s 62 = (Nat.sqrt (Vn * Vd * 4 ^ P0) : ℤ)) (asgP 69 76 fnE)
      (fun τ => (R τ ∧ τ.s 62 = (Nat.sqrt (Vn * Vd * 4 ^ P0) : ℤ)) ∧
        τ.s 69 = ((2 * Mn * En * (Vd * 2 ^ P0) : ℕ) : ℤ)) (fnE.cb K L + 80) :=
    asg_HT hO1 76 K 76 69 fnE _ _ _ ng nl le_rfl nd
      (fun σ h => by
        have C := hRv σ h.1.1
        have sdd : fnE.Sd L K μ [] σ := by
          simp only [fnE, Sd_qm, Sd_qP, Sd_qv, Sd_qc, ev_qv, C.h64, C.h67, C.h73, C.h58, Int.toNat_natCast]
          exact ⟨⟨⟨l2, leaf_nat B.hM.1⟩, leaf_nat B.hE.1⟩, leaf_nat B.hV.2, leaf_nat hPμ, B.hPK, fun _ _ => l2⟩
        refine ⟨Ex.ok_of_sdW nn B.hμ1 (Ex.envB0 μ) B.hKμ sdd (Ex.envZ0 μ) HO.hn, ?_, h.1.1, h.2⟩
        simp only [fnE, ev_qm, ev_qP, ev_qv, ev_qc, C.h64, C.h67, C.h73, C.h58, Int.toNat_natCast, prod_const,
          card_range]
        push_cast; ring)
      (fun σ τ h hs hA => ⟨hR.asg 69 (by simp) σ τ h.1 hs hA, (hs 62 (by decide) (by decide)).trans h.2⟩)
  have a4 : HT O L (fun τ => (R τ ∧ τ.s 62 = (Nat.sqrt (Vn * Vd * 4 ^ P0) : ℤ)) ∧
        τ.s 69 = ((2 * Mn * En * (Vd * 2 ^ P0) : ℕ) : ℤ)) (asgP 66 76 fdE)
      (fun τ => (R τ ∧ τ.s 69 = ((2 * Mn * En * (Vd * 2 ^ P0) : ℕ) : ℤ)) ∧
        τ.s 66 = ((Md * Ed * Nat.sqrt (Vn * Vd * 4 ^ P0) : ℕ) : ℤ)) (fdE.cb K L + 80) :=
    asg_HT hO1 76 K 76 66 fdE _ _ _ dg dl le_rfl dd
      (fun σ h => by
        have C := hRv σ h.1.1
        have hsq : Nat.sqrt (Vn * Vd * 4 ^ P0) ≤ 2 ^ μ := le_trans (Nat.sqrt_le_self _) B.sq.hSμ
        have sdd : fdE.Sd L K μ [] σ := by
          simp only [fdE, Sd_qm, Sd_qv, C.h65, C.h68, h.1.2]
          exact ⟨⟨leaf_nat B.hM.2, leaf_nat B.hE.2⟩, leaf_nat hsq⟩
        refine ⟨Ex.ok_of_sdW dn B.hμ1 (Ex.envB0 μ) B.hKμ sdd (Ex.envZ0 μ) HO.hd, ?_, h.1.1, h.2⟩
        simp only [fdE, ev_qm, ev_qv, C.h65, C.h68, h.1.2]; push_cast; ring)
      (fun σ τ h hs hA => ⟨hR.asg 66 (by simp) σ τ h.1 hs hA, (hs 69 (by decide) (by decide)).trans h.2⟩)
  exact (HT.seq hO1 a1 (HT.seq hO1 a2 (HT.seq hO1 a3 a4))).post fun τ h => ⟨h.1.1, h.1.2, h.2⟩

end HL

end RM

end RegularSampling
