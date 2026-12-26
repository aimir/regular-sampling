/-
  The coin biases' HL programs at a node.

  `coinPG` (the generic coin) and `coinPF` (the FB-fallback coin) are `HL.coinPr` with the parent's block
  (`F_p`, `q(S)`, `K_m`), the setup (`B̃`), the child's part (by type: formula child `F_p, K_m`, hand-off child
  `c_FB′`, BASE child validity; or the FB-fallback child's `c_FB`) and the combination (`HL.aJ` of the fraction).
  `cvG` / `cvF` are the register values at a node and precision index `j`; `coinPG_HT` / `coinPF_HT` give the
  programs' triples from the blocks' triples.
-/
import RegularSampling.Full.CoinNode
import RegularSampling.Full.CoinLoop
import RegularSampling.Full.FormSet
import RegularSampling.Machine.RM.FpVld

namespace RegularSampling

namespace FullParams

open RM RM.Comp

noncomputable section

/-! ### The programs -/

/-- The generic coin's HL program. -/
def coinPG (Θ : FullParams) (c₀ c₁ p₀ : ℕ) : HL.HS 160 24 :=
  HL.coinPr (HL.vBlk c₀ c₁ p₀ 64 62 (qn Θ.cp) (qd Θ.cp) Θ.m₁) (HL.setP Θ.setK)
    (HL.chG (HL.cBlk c₀ c₁ p₀ 64 62 (qn Θ.cp) (qd Θ.cp) Θ.m₁) HL.hBlk HL.vlB) (HL.combG (qn Θ.Γ) (qd Θ.Γ))

/-- The FB-fallback coin's HL program. -/
def coinPF (Θ : FullParams) (c₀ c₁ p₀ : ℕ) : HL.HS 160 24 :=
  HL.coinPr (HL.vBlk c₀ c₁ p₀ 64 62 (qn Θ.cp) (qd Θ.cp) Θ.m₁) (HL.setP Θ.setK) (HL.chS HL.hBlk 49 50)
    (HL.combF (qn Θ.Γ) (qd Θ.Γ))

/-! ### The values at a node -/

section Vals

variable (Θ : FullParams) (c₀ c₁ p₀ : ℕ) {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) (j : ℕ)

/-- The parent's `F_p` input at precision `j + 5`. -/
abbrev pI : HL.FpIn := nodeI c₀ c₁ p₀ d v u (j + 5)

/-- The child's `F_p` input. -/
abbrev cI : HL.FpIn := nodeI c₀ c₁ p₀ d (v.expose u S) 0 (j + 5)

/-- The parent's values: `F_p`, `q(S)`, `K_m`. -/
def cvA : Fin 6 → ℤ :=
  ![((pI c₀ c₁ p₀ d v u j).Fn : ℤ), ((pI c₀ c₁ p₀ d v u j).Fd : ℤ),
    (HL.qNv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) (pI c₀ c₁ p₀ d v u j).w (encE S) : ℤ),
    (HL.qDv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) (pI c₀ c₁ p₀ d v u j).w (encE S) : ℤ),
    HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ (pI c₀ c₁ p₀ d v u j).m, HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ (pI c₀ c₁ p₀ d v u j).m]

/-- The parent's type code. -/
abbrev tvC : ℕ := tyCode (Θ.nodeType d v)

/-- The child's type code. -/
abbrev tcC : ℕ := tyCode (Θ.nodeType d (v.expose u S))

/-- `B̃`'s numerator and denominator, from the setup. -/
def cvB : Fin 2 → ℤ :=
  ![((Θ.setK.bn * HL.tS Θ.setK n d (encE v.E) (encA v.A) (tvC Θ d v) / HL.gS Θ.setK n d (encE v.E) (encA v.A) (tvC Θ d v) :
      ℕ) : ℤ),
    ((Θ.setK.bd / HL.gS Θ.setK n d (encE v.E) (encA v.A) (tvC Θ d v) : ℕ) : ℤ)]

/-- The child's residual positions and degrees. -/
abbrev cm : ℕ := (resL (encE (v.expose u S).E) n).length
abbrev cys : ℕ → ℕ := fun q => rdY n d (encE (v.expose u S).E) (encA (v.expose u S).A) (HL.resR (encE (v.expose u S).E) n q)

/-- The generic coin's child values, by the child's type. -/
def cvC : Fin 4 → ℤ :=
  if 3 < tcC Θ d v u S then
    ![((cI c₀ c₁ p₀ d v u S j).Fn : ℤ), ((cI c₀ c₁ p₀ d v u S j).Fd : ℤ),
      HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m, HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m]
  else if tcC Θ d v u S = 3 then
    ![(HL.fbNp (cm v u S) (cys d v u S) : ℤ), (HL.fbDp (cm v u S) (cys d v u S) : ℤ), 0, 0]
  else ![HL.vldV n d (encE (v.expose u S).E) (encA (v.expose u S).A), 0, 0, 0]

/-- The FB-fallback coin's child values. -/
def cvCF : Fin 4 → ℤ := ![(HL.fbN (cm v u S) (cys d v u S) : ℤ), (HL.fbD (cm v u S) (cys d v u S) : ℤ), 0, 0]

/-- The values, for the child's values `cc` and the result `res`. -/
def cv0 (cc : Fin 4 → ℤ) (res : ℤ) : HL.CVals :=
  ⟨n, d, encE v.E, encA v.A, u, encE S, j, tvC Θ d v, encE (v.expose u S).E, encA (v.expose u S).A,
    tcC Θ d v u S, ncV n d (v.expose u S) (tcC Θ d v u S), cvA Θ c₀ c₁ p₀ d v u S j, cvB Θ d v, cc, res⟩

/-- **The generic coin's values.** -/
def cvG : HL.CVals :=
  cv0 Θ c₀ c₁ p₀ d v u S j (cvC Θ c₀ c₁ p₀ d v u S j)
    (HL.aJ j (HL.xGN (qn Θ.Γ) (qd Θ.Γ) (cv0 Θ c₀ c₁ p₀ d v u S j (cvC Θ c₀ c₁ p₀ d v u S j) 0))
      (HL.xGD (qn Θ.Γ) (qd Θ.Γ) (cv0 Θ c₀ c₁ p₀ d v u S j (cvC Θ c₀ c₁ p₀ d v u S j) 0)))

/-- **The FB-fallback coin's values.** -/
def cvF : HL.CVals :=
  cv0 Θ c₀ c₁ p₀ d v u S j (cvCF d v u S)
    (HL.aJ j (HL.xFN (qd Θ.Γ) (cv0 Θ c₀ c₁ p₀ d v u S j (cvCF d v u S) 0))
      (HL.xFD (qn Θ.Γ) (cv0 Θ c₀ c₁ p₀ d v u S j (cvCF d v u S) 0)))

theorem xGN_cv0 (res : ℤ) : HL.xGN (qn Θ.Γ) (qd Θ.Γ) (cv0 Θ c₀ c₁ p₀ d v u S j (cvC Θ c₀ c₁ p₀ d v u S j) res) =
    HL.xGN (qn Θ.Γ) (qd Θ.Γ) (cv0 Θ c₀ c₁ p₀ d v u S j (cvC Θ c₀ c₁ p₀ d v u S j) 0) := rfl

theorem xGD_cv0 (res : ℤ) : HL.xGD (qn Θ.Γ) (qd Θ.Γ) (cv0 Θ c₀ c₁ p₀ d v u S j (cvC Θ c₀ c₁ p₀ d v u S j) res) =
    HL.xGD (qn Θ.Γ) (qd Θ.Γ) (cv0 Θ c₀ c₁ p₀ d v u S j (cvC Θ c₀ c₁ p₀ d v u S j) 0) := rfl

end Vals


/-! ### The triples -/

section Triples

variable (Θ : FullParams) (c₀ c₁ p₀ : ℕ) {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) (j : ℕ)

/-- **The generic coin's triple**, from the blocks' triples. -/
theorem coinPG_HT {O L SV ST SC SH SB : ℕ} (hO1 : 1 ≤ O) (hOj : j + 6 < O) {K μ : ℕ}
    (hV : HL.HT O L (fun σ => (HL.PIn n d (encE v.E) (encA v.A) u (HL.pull HL.fL HL.gL σ) ∧
        σ.s 37 = ((j + 5 : ℕ) : ℤ)) ∧ σ.s 26 = encE S) (HL.vBlk c₀ c₁ p₀ 64 62 (qn Θ.cp) (qd Θ.cp) Θ.m₁)
      (fun σ => σ.s 69 = (cvG Θ c₀ c₁ p₀ d v u S j).a 0 ∧ σ.s 66 = (cvG Θ c₀ c₁ p₀ d v u S j).a 1 ∧
        σ.s 53 = (cvG Θ c₀ c₁ p₀ d v u S j).a 2 ∧ σ.s 54 = (cvG Θ c₀ c₁ p₀ d v u S j).a 3 ∧
        σ.s 55 = (cvG Θ c₀ c₁ p₀ d v u S j).a 4 ∧ σ.s 56 = (cvG Θ c₀ c₁ p₀ d v u S j).a 5) SV)
    (hT : HL.HT O L (HL.SIn n d (encE v.E) (encA v.A) (tvC Θ d v)) (HL.setP Θ.setK)
      (fun σ => σ.s 12 = (cvG Θ c₀ c₁ p₀ d v u S j).b 0 ∧ σ.s 13 = (cvG Θ c₀ c₁ p₀ d v u S j).b 1) ST)
    (hC : 3 < tcC Θ d v u S → HL.HT O L (fun σ => HL.PIn n d (encE (v.expose u S).E) (encA (v.expose u S).A) 0
        (HL.pull HL.fL HL.gL σ) ∧ σ.s 37 = ((j + 5 : ℕ) : ℤ)) (HL.cBlk c₀ c₁ p₀ 64 62 (qn Θ.cp) (qd Θ.cp) Θ.m₁)
      (fun σ => σ.s 69 = (cvG Θ c₀ c₁ p₀ d v u S j).c 0 ∧ σ.s 66 = (cvG Θ c₀ c₁ p₀ d v u S j).c 1 ∧
        σ.s 55 = (cvG Θ c₀ c₁ p₀ d v u S j).c 2 ∧ σ.s 56 = (cvG Θ c₀ c₁ p₀ d v u S j).c 3) SC)
    (hH : tcC Θ d v u S = 3 → HL.HT O L (fun σ => HL.PIn n d (encE (v.expose u S).E) (encA (v.expose u S).A) 0
        (HL.pull HL.fL HL.gL σ)) HL.hBlk
      (fun σ => σ.s 51 = (cvG Θ c₀ c₁ p₀ d v u S j).c 0 ∧ σ.s 52 = (cvG Θ c₀ c₁ p₀ d v u S j).c 1) SH)
    (hB : tcC Θ d v u S < 3 → HL.HT O L (fun σ => HL.PIn n d (encE (v.expose u S).E) (encA (v.expose u S).A) 0
        (HL.pull HL.fL HL.gL σ)) HL.vlB
      (fun σ => σ.s 57 = (cvG Θ c₀ c₁ p₀ d v u S j).c 0 ∧ σ.s 58 = (cvG Θ c₀ c₁ p₀ d v u S j).c 1) SB)
    (BC : HL.CB (qn Θ.Γ) (qd Θ.Γ) (cvG Θ c₀ c₁ p₀ d v u S j) (HL.xGN (qn Θ.Γ) (qd Θ.Γ) (cvG Θ c₀ c₁ p₀ d v u S j))
      (HL.xGD (qn Θ.Γ) (qd Θ.Γ) (cvG Θ c₀ c₁ p₀ d v u S j)) K μ)
    (OC : HL.CO (HL.xGNE (qn Θ.Γ) (qd Θ.Γ)) (HL.xGDE (qn Θ.Γ) (qd Θ.Γ)) K μ O) :
    HL.HT O L (fun τ => (cvG Θ c₀ c₁ p₀ d v u S j).F HL.rIn τ ∧ HL.CVals.Z HL.rZ τ) (coinPG Θ c₀ c₁ p₀)
      (fun τ => τ.s 128 = (cvG Θ c₀ c₁ p₀ d v u S j).res)
      (((HL.pE.cb 0 L + 80) + (HL.cpsS HL.loadV + (SV + HL.cpsS HL.saveV))) +
        ((HL.cpsS HL.loadT + (((.c 0 : HL.EC).cb 0 L + 80) + (ST + (HL.cpsS HL.saveT + ((HL.isFE.cb 0 L + 80) +
          (HL.isHE.cb 0 L + 80)))))) +
        ((30 + max (HL.cpsS HL.loadC + (((.c 0 : HL.EC).cb 0 L + 80) + (SC + HL.cpsS HL.saveC)))
          (30 + max (HL.cpsS HL.loadH + (((.c 0 : HL.EC).cb 0 L + 80) + (SH + HL.cpsS [(120, 51), (121, 52)])))
            (HL.cpsS HL.loadH + (((.c 0 : HL.EC).cb 0 L + 80) + (SB + HL.cpsS [(120, 57), (121, 58)]))))) +
        (HL.cpsS HL.loadB + ((((HL.xGNE (qn Θ.Γ) (qd Θ.Γ)).cb K L + 80) + (((HL.xGDE (qn Θ.Γ) (qd Θ.Γ)).cb K L + 80) +
          (HL.rndE.cb K L + 80))) + HL.cpsS [(128, 20)]))))) := by
  have hc3 : ∀ h : tcC Θ d v u S = 3, (cvG Θ c₀ c₁ p₀ d v u S j).c 2 = 0 ∧ (cvG Θ c₀ c₁ p₀ d v u S j).c 3 = 0 :=
    fun h => by
      have h' : ¬ 3 < tcC Θ d v u S := by omega
      simp only [cvG, cv0, cvC, if_neg h', if_pos h]; exact ⟨rfl, rfl⟩
  have hc2 : ∀ h : tcC Θ d v u S < 3, (cvG Θ c₀ c₁ p₀ d v u S j).c 2 = 0 ∧ (cvG Θ c₀ c₁ p₀ d v u S j).c 3 = 0 :=
    fun h => by
      have h' : ¬ 3 < tcC Θ d v u S := by omega
      have h'' : tcC Θ d v u S ≠ 3 := by omega
      simp only [cvG, cv0, cvC, if_neg h', if_neg h'']; exact ⟨rfl, rfl⟩
  have hres : (cvG Θ c₀ c₁ p₀ d v u S j).res = HL.aJ (cvG Θ c₀ c₁ p₀ d v u S j).j
      (HL.xGN (qn Θ.Γ) (qd Θ.Γ) (cvG Θ c₀ c₁ p₀ d v u S j)) (HL.xGD (qn Θ.Γ) (qd Θ.Γ) (cvG Θ c₀ c₁ p₀ d v u S j)) :=
    rfl
  have hB' := HL.combG_HT (L := L) hO1 BC OC
  rw [← hres] at hB'
  exact HL.coinPr_HT hO1 _ hOj hV hT (HL.chG_HT hO1 _ hC hH hc3 hB hc2) hB'


/-- **The FB-fallback coin's triple**, from the blocks' triples. -/
theorem coinPF_HT {O L SV ST SH : ℕ} (hO1 : 1 ≤ O) (hOj : j + 6 < O) {K μ : ℕ}
    (hV : HL.HT O L (fun σ => (HL.PIn n d (encE v.E) (encA v.A) u (HL.pull HL.fL HL.gL σ) ∧
        σ.s 37 = ((j + 5 : ℕ) : ℤ)) ∧ σ.s 26 = encE S) (HL.vBlk c₀ c₁ p₀ 64 62 (qn Θ.cp) (qd Θ.cp) Θ.m₁)
      (fun σ => σ.s 69 = (cvF Θ c₀ c₁ p₀ d v u S j).a 0 ∧ σ.s 66 = (cvF Θ c₀ c₁ p₀ d v u S j).a 1 ∧
        σ.s 53 = (cvF Θ c₀ c₁ p₀ d v u S j).a 2 ∧ σ.s 54 = (cvF Θ c₀ c₁ p₀ d v u S j).a 3 ∧
        σ.s 55 = (cvF Θ c₀ c₁ p₀ d v u S j).a 4 ∧ σ.s 56 = (cvF Θ c₀ c₁ p₀ d v u S j).a 5) SV)
    (hT : HL.HT O L (HL.SIn n d (encE v.E) (encA v.A) (tvC Θ d v)) (HL.setP Θ.setK)
      (fun σ => σ.s 12 = (cvF Θ c₀ c₁ p₀ d v u S j).b 0 ∧ σ.s 13 = (cvF Θ c₀ c₁ p₀ d v u S j).b 1) ST)
    (hH : HL.HT O L (fun σ => HL.PIn n d (encE (v.expose u S).E) (encA (v.expose u S).A) 0
        (HL.pull HL.fL HL.gL σ)) HL.hBlk
      (fun σ => σ.s 49 = (cvF Θ c₀ c₁ p₀ d v u S j).c 0 ∧ σ.s 50 = (cvF Θ c₀ c₁ p₀ d v u S j).c 1) SH)
    (BC : HL.CB (qn Θ.Γ) (qd Θ.Γ) (cvF Θ c₀ c₁ p₀ d v u S j) (HL.xFN (qd Θ.Γ) (cvF Θ c₀ c₁ p₀ d v u S j))
      (HL.xFD (qn Θ.Γ) (cvF Θ c₀ c₁ p₀ d v u S j)) K μ)
    (OC : HL.CO (HL.xFNE (qd Θ.Γ)) (HL.xFDE (qn Θ.Γ)) K μ O) :
    HL.HT O L (fun τ => (cvF Θ c₀ c₁ p₀ d v u S j).F HL.rIn τ ∧ HL.CVals.Z HL.rZ τ) (coinPF Θ c₀ c₁ p₀)
      (fun τ => τ.s 128 = (cvF Θ c₀ c₁ p₀ d v u S j).res)
      (((HL.pE.cb 0 L + 80) + (HL.cpsS HL.loadV + (SV + HL.cpsS HL.saveV))) +
        ((HL.cpsS HL.loadT + (((.c 0 : HL.EC).cb 0 L + 80) + (ST + (HL.cpsS HL.saveT + ((HL.isFE.cb 0 L + 80) +
          (HL.isHE.cb 0 L + 80)))))) +
        ((HL.cpsS HL.loadH + (((.c 0 : HL.EC).cb 0 L + 80) + (SH + HL.cpsS [(120, 49), (121, 50)]))) +
        (HL.cpsS HL.loadB + ((((HL.xFNE (qd Θ.Γ)).cb K L + 80) + (((HL.xFDE (qn Θ.Γ)).cb K L + 80) +
          (HL.rndE.cb K L + 80))) + HL.cpsS [(128, 20)]))))) := by
  have hres : (cvF Θ c₀ c₁ p₀ d v u S j).res = HL.aJ (cvF Θ c₀ c₁ p₀ d v u S j).j
      (HL.xFN (qd Θ.Γ) (cvF Θ c₀ c₁ p₀ d v u S j)) (HL.xFD (qn Θ.Γ) (cvF Θ c₀ c₁ p₀ d v u S j)) := rfl
  have hB' := HL.combF_HT (L := L) hO1 BC OC
  rw [← hres] at hB'
  exact HL.coinPr_HT hO1 _ hOj hV hT (HL.chS_HT hO1 _ (by decide) (by decide) hH ⟨rfl, rfl⟩) hB'

end Triples

end

end FullParams

end RegularSampling
