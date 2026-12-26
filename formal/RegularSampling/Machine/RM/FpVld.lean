/-
  Certified numerics on the machine: the BASE child's validity flag (layout `HS 96 24`).

  At a BASE-type child the count comes from the counting table, which is the number of completions when every residual
  degree is below the residual count `m`; otherwise the child has no completions. `vlB` reads the child and writes
  `∏_{q < m} [y_q < m]` into `57` and `0` into `58` (`vlB_HT`).
-/
import RegularSampling.Machine.RM.FpPar

namespace RegularSampling

namespace RM

namespace HL

open Num Finset FullParams Comp

/-- The flag's value. -/
def vldV (n d E A : ℕ) : ℤ :=
  ∏ q ∈ range (resL E n).length, if (rdY n d E A (resR E n q) : ℤ) < (resL E n).length then 1 else 0

/-- The constant `0`. -/
def zeroE : Ex 96 24 := qc 0

/-- The flag: `∏_{q < m} [A₀[q] < m]`, with `m` in `0`. -/
def vldE : E := qP (qv 0) (ql (qg 0 (qL 0)) (qv 0))

theorem vld_chk : vldE.gv 76 = true ∧ vldE.lc 0 = true ∧ 76 + vldE.dep ≤ 96 ∧ vldE.ni = true ∧
    zeroE.gv 76 = true ∧ zeroE.lc 0 = true ∧ 76 + zeroE.dep ≤ 96 ∧ zeroE.ni = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩ <;> simp [vldE, zeroE, qc, qP, qv, ql, qg, qL, Ex.dep]

theorem vldE_ev {σ : St 96 24} {m : ℕ} {y : ℕ → ℕ} (h0 : σ.s 0 = m) (hy : ∀ q < m, σ.A 0 q = y q) :
    vldE.ev [] σ = ∏ q ∈ range m, if (y q : ℤ) < m then 1 else 0 := by
  simp only [vldE, ev_qP, ev_qv, ev_ql, ev_qg, ev_qL, List.getD_cons_zero, h0, Int.toNat_natCast]
  refine prod_congr rfl fun q hq => ?_
  rw [hy q (mem_range.1 hq)]

/-- The size hypotheses of the block. -/
structure VLB (m : ℕ) (y : ℕ → ℕ) (K μ L : ℕ) : Prop where
  hμ1 : 1 ≤ μ
  hKμ : K ≤ 2 ^ μ
  hmK : m ≤ K
  hmL : m ≤ L
  hy : ∀ q < m, y q ≤ 2 ^ μ

theorem vldE_sd {σ : St 96 24} {m K μ L : ℕ} {y : ℕ → ℕ} (h0 : σ.s 0 = m) (hy : ∀ q < m, σ.A 0 q = y q)
    (B : VLB m y K μ L) : vldE.Sd L K μ [] σ := by
  have hmK := B.hmK
  have hmL := B.hmL
  have hm : |(m : ℤ)| ≤ 2 ^ μ := leaf_nat (le_trans B.hmK B.hKμ)
  simp only [vldE, Sd_qP, Sd_ql, Sd_qg, Sd_qv, Sd_qL, ev_qv, ev_qL, List.getD_cons_zero, h0, Int.toNat_natCast]
  refine ⟨hm, by omega, fun j hj => ⟨⟨trivial, by positivity, by push_cast; omega, ?_⟩, hm⟩⟩
  rw [hy j hj]; exact leaf_nat (B.hy j hj)

theorem vldE_O {K μ O : ℕ} (hO : (2 : ℤ) ^ (μ * vldE.WA K) < O) : (2 : ℤ) ^ (μ * vldE.WA K) < O := hO

/-- **The validity block.** -/
def vlB : HS 96 24 := .seq (parseP.rename fL gL) (.seq (asgP 57 76 vldE) (asgP 58 76 zeroE))

/-- The operation count of the block. -/
def vlS (K L n : ℕ) : ℕ := parseS L n + ((vldE.cb K L + 80) + (zeroE.cb K L + 80))

theorem vlB_HT {n d E A O L K μ : ℕ} (hO1 : 1 ≤ O) (BP : ParseOK n d E A 0 O L)
    (B : VLB (resL E n).length (fun q => rdY n d E A (resR E n q)) K μ L)
    (hO : (2 : ℤ) ^ (μ * vldE.WA K) < O) (hO0 : (2 : ℤ) ^ (μ * zeroE.WA K) < O) :
    HT O L (fun τ => PIn n d E A 0 (pull fL gL τ)) vlB (fun τ => τ.s 57 = vldV n d E A ∧ τ.s 58 = 0)
      (vlS K L n) := by
  obtain ⟨vg, vl, vd, vn, zg, zl, zd, zn⟩ := vld_chk
  set m := (resL E n).length
  set y : ℕ → ℕ := fun q => rdY n d E A (resR E n q)
  have t1 := (parseP_HT5 (L := L) BP).rename fL_inj gL_inj (R := fun _ => True) (fun _ _ _ => trivial)
  set R : St 96 24 → Prop := fun τ => τ.s 0 = m ∧ ∀ q < m, τ.A 0 q = y q with hRdef
  have hR : VStable {57, 58} R := fun σ τ h hs hA =>
    ⟨(hs 0 (by decide) (by decide)).trans h.1, fun q hq => by rw [hA]; exact h.2 q hq⟩
  have a1 : HT O L R (asgP 57 76 vldE) (fun τ => R τ ∧ τ.s 57 = vldV n d E A) (vldE.cb K L + 80) :=
    asg_HT hO1 76 K 76 57 _ R R _ vg vl le_rfl vd
      (fun σ h => ⟨Ex.ok_of_sdW vn B.hμ1 (Ex.envB0 μ) B.hKμ (vldE_sd h.1 h.2 B) (Ex.envZ0 μ) hO,
        vldE_ev h.1 h.2, h⟩) (hR.asg 57 (by simp))
  have a2 : HT O L (fun τ => R τ ∧ τ.s 57 = vldV n d E A) (asgP 58 76 zeroE)
      (fun τ => (R τ ∧ τ.s 57 = vldV n d E A) ∧ τ.s 58 = 0) (zeroE.cb K L + 80) :=
    asg_HT hO1 76 K 76 58 _ _ _ _ zg zl le_rfl zd
      (fun σ h => ⟨Ex.ok_of_sdW zn B.hμ1 (Ex.envB0 μ) B.hKμ (by simp [zeroE, qc, Ex.Sd]) (Ex.envZ0 μ) hO0,
        by simp [zeroE, qc, Ex.ev], h⟩)
      (fun σ τ h hs hA => ⟨hR.asg 58 (by simp) σ τ h.1 hs hA, (hs 57 (by decide) (by decide)).trans h.2⟩)
  have c := HT.seq hO1 t1 ((HT.seq hO1 a1 a2).pre fun τ h => by
    obtain ⟨⟨-, h0, -, hy, -⟩, -⟩ := h
    exact ⟨h0, hy⟩)
  exact (c.pre fun τ h => ⟨h, trivial⟩).post fun τ h => ⟨h.1.2, h.2⟩

end HL

end RM

end RegularSampling
