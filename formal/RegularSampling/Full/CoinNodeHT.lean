/-
  The coin biases' HL programs at a node: the blocks' triples at a common offset.

  For an offset `κ` (`O = 2^κ`) and an array bound `L` above explicit requirements, every block of the coin programs
  has its triple at `(O, L)`: the setup (`coin_setT`), the parent's block (`coin_parV`), the child's blocks
  (`coin_chH`, `coin_chB`, the formula child inside `coinG_node`); so do the two coin programs (`coinG_node`,
  `coinF_node`).
-/
import RegularSampling.Full.CoinOK
import RegularSampling.Machine.RM.FpFBBound
import RegularSampling.Machine.RM.FpKBound
import RegularSampling.Machine.RM.FpCombBound

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp Num

noncomputable section

variable (Θ : FullParams)

/-! ### The setup -/

/-- **The setup's triple** at a formula node, for any offset above `kap`. -/
theorem coin_setT (hΘ : Θ.Supported) {n d : ℕ} (h2 : 2 * d ≤ n - 1) (hne : (regAdj n d).Nonempty) {v : RegNode n}
    (hvis : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v) (hform : (Θ.nodeType d v).isFormula = true)
    (h : v.residual.Nonempty) {κ L : ℕ} (hκ : kap (Θ.setK.S + 4) n ≤ κ) (hL : n < L) :
    HL.HT (2 ^ κ) L (HL.SIn n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v))) (HL.setP Θ.setK)
      (fun τ' => τ'.s 25 = HL.uS Θ.setK n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v)) ∧
        τ'.s 12 = ((Θ.setK.bn * HL.tS Θ.setK n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v)) /
          HL.gS Θ.setK n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v)) : ℕ) : ℤ) ∧
        τ'.s 13 = ((Θ.setK.bd / HL.gS Θ.setK n d (encE v.E) (encA v.A) (tyCode (Θ.nodeType d v)) : ℕ) : ℤ) ∧
        τ'.s 14 = ((2 * HL.mS n (encE v.E) * HL.mS n (encE v.E) : ℕ) : ℤ))
      (HL.setSB L n (HL.kK Θ.setK n d (HL.mS n (encE v.E))) Θ.setK.bd) := by
  obtain ⟨-, hm4, -⟩ := Θ.formula_node_facts hΘ h2 hne hvis hform
  have h' := h
  obtain ⟨j0, hj0⟩ := h'
  obtain ⟨hQ, hP, hR, -, -⟩ := Θ.formula_pos v hΘ h2 hform hj0
  have hd : d ≤ n - 1 := by omega
  have hmS : HL.mS n (encE v.E) = v.m := mS_enc v
  have hmn : v.m ≤ n := by unfold RegNode.m; exact (Finset.card_le_univ _).trans (by simp)
  have hYle : ∀ q < HL.mS n (encE v.E), HL.yS n d (encE v.E) (encA v.A) q ≤ HL.mS n (encE v.E) - 1 := by
    intro q hq
    rw [hmS] at hq ⊢
    have e := yS_enc v (d := d) ⟨q, hq⟩
    simp only at e
    rw [e]
    obtain ⟨-, -, -, -, h5⟩ := Θ.formula_pos v hΘ h2 hform (ep_mem v ⟨q, hq⟩)
    omega
  have hpos : tyCode (Θ.nodeType d v) = 4 → ∀ q < HL.mS n (encE v.E),
      0 < (HL.scK Θ.setK n d (HL.mS n (encE v.E)) (HL.yS n d (encE v.E) (encA v.A) q)).2 := by
    intro _ q hq
    rw [hmS] at hq ⊢
    have e := yS_enc v (d := d) ⟨q, hq⟩
    simp only at e
    rw [e, scK_eq Θ (by omega)]
    obtain ⟨-, -, -, h4, h5⟩ := Θ.formula_pos v hΘ h2 hform (ep_mem v ⟨q, hq⟩)
    exact Θ.scN_pos n d v.m (by linarith [hΘ.1.K_ge]) hQ hP h4 h5
  have hbnS : Θ.setK.bn ≤ Θ.setK.S := by simp only [HL.SetK.S]; omega
  have hcenS : Θ.setK.cen ≤ Θ.setK.S + 4 := by simp only [HL.SetK.S]; omega
  have hkK : HL.kK Θ.setK n d (HL.mS n (encE v.E)) ≤ Θ.setK.cen * n + 1 :=
    kK_le _ hd hQ (qd_pos _) (by rw [hmS]; exact hmn)
  obtain ⟨a1, a2, -, -, -⟩ := kap_arith (Θ.setK.S + 4) n _ _ hkK hcenS (by omega)
  have hκ2 : κ < 2 ^ κ := Nat.lt_two_pow_self
  obtain ⟨b1, b2, b3, b4⟩ := kap_bounds (Θ.setK.S + 4) n
  have hκκ : 2 ^ kap (Θ.setK.S + 4) n ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hκ
  have hT := (b4 Θ.setK.bn _ (by omega) a1).trans_le hκκ
  have hE : encE v.E < 2 ^ n := encE_lt v.E
  have hA : encA v.A < 2 ^ (n * n) := encA_lt v.A
  have hpn : 2 ^ n < 2 ^ κ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hnn : 2 ^ (n * n) < 2 ^ κ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
  have B : HL.ParseOK n d (encE v.E) (encA v.A) 0 (2 ^ κ) L :=
    ⟨by omega, by omega, hpn, by omega, by omega, by positivity, hL⟩
  exact HL.setP_HT Θ.setK B (Z := n + (Θ.setK.S + 4)) (by omega) (b3.trans_le hκκ) hT (qd_pos _)
    (by rw [hmS]; omega) hQ hd (qd_pos _) hYle hpos


/-! ### The parent's block -/

/-- The `q` block's offset requirement. -/
def qReq (I : HL.FpIn) : ℕ :=
  qμ I * (HL.kQE.WA (qK I) + HL.pQE.WA (qK I) + HL.eQE.WA (qK I) + HL.cQE.WA (qK I) + HL.nQE.WA (qK I) +
    HL.dQE.WA (qK I))

/-- The `K_m` block's offset requirement. -/
def kReq (a b m₁ n : ℕ) : ℕ :=
  (n + 1 + a + b + m₁) * ((HL.kNE a b m₁).WA (n + 1) + (HL.kDE a b m₁).WA (n + 1))

theorem lt_of_mul_le_sum {μ w W κ : ℕ} (hw : w ≤ W) (h : μ * W < κ) : (2 : ℤ) ^ (μ * w) < ((2 ^ κ : ℕ) : ℤ) :=
  HL.two_pow_lt_two_pow ((Nat.mul_le_mul_left μ hw).trans_lt h)

/-- **The parent's block's triple** at a formula node. -/
theorem coin_parV (hΘ : Θ.Supported) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {n d : ℕ} (h2 : 2 * d ≤ n - 1)
    (hne : (regAdj n d).Nonempty) {v : RegNode n} (hvis : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v)
    (hform : (Θ.nodeType d v).isFormula = true) (u : Fin n) (S : Finset (Fin n)) (j : ℕ) {κ L : ℕ}
    (hκF : (pI c₀ c₁ p₀ d v u j).κ ≤ κ) (hLF : (pI c₀ c₁ p₀ d v u j).La ≤ L) (hnL : n < L) (hκn : n * n + 3 ≤ κ)
    (hκq : qReq (pI c₀ c₁ p₀ d v u j) < κ) (hκk : kReq (qn Θ.cp) (qd Θ.cp) Θ.m₁ n < κ) :
    HL.HT (2 ^ κ) L (fun σ => (HL.PIn n d (encE v.E) (encA v.A) u (HL.pull HL.fL HL.gL σ) ∧
        σ.s 37 = ((j + 5 : ℕ) : ℤ)) ∧ σ.s 26 = encE S) (HL.vBlk c₀ c₁ p₀ 64 62 (qn Θ.cp) (qd Θ.cp) Θ.m₁)
      (fun σ => σ.s 69 = (cvG Θ c₀ c₁ p₀ d v u S j).a 0 ∧ σ.s 66 = (cvG Θ c₀ c₁ p₀ d v u S j).a 1 ∧
        σ.s 53 = (cvG Θ c₀ c₁ p₀ d v u S j).a 2 ∧ σ.s 54 = (cvG Θ c₀ c₁ p₀ d v u S j).a 3 ∧
        σ.s 55 = (cvG Θ c₀ c₁ p₀ d v u S j).a 4 ∧ σ.s 56 = (cvG Θ c₀ c₁ p₀ d v u S j).a 5)
      (HL.vS (pI c₀ c₁ p₀ d v u j) (pI c₀ c₁ p₀ d v u j).Kf L (qK (pI c₀ c₁ p₀ d v u j)) (n + 1) (qn Θ.cp)
        (qd Θ.cp) Θ.m₁) := by
  set I := pI c₀ c₁ p₀ d v u j with hI
  have HI : I.Inp Θ.formC := Θ.nodeI_inp hΘ h2 hne hvis hform hc₀ hK u.2 (j + 5)
  have hO1 : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have H := I.fpOK_ge HI hκF hLF
  have hκ2 : κ < 2 ^ κ := Nat.lt_two_pow_self
  have hnκ : n < κ := by have := Nat.le_mul_self n; omega
  have hpn : 2 ^ n < 2 ^ κ := Nat.pow_lt_pow_right (by norm_num) hnκ
  have hnn : 2 ^ (n * n) < 2 ^ κ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hE : encE v.E < 2 ^ n := encE_lt v.E
  have hA : encA v.A < 2 ^ (n * n) := encA_lt v.A
  have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
  have hdn : d ≤ n := by omega
  have BP : HL.ParseOK I.n I.d I.E I.A I.u (2 ^ κ) L :=
    ⟨by show encE v.E < _; omega, by show encA v.A < _; omega, hpn, by show d < _; omega,
      by show n + 3 ≤ _; have := Nat.le_mul_self n; omega,
      by show (u : ℕ) < _; have := u.2; omega, hnL⟩
  have BQ := qB_node HI (S := encE S) (encE_lt S) hnL
  have hq : ∀ w, w ≤ HL.kQE.WA (qK I) + HL.pQE.WA (qK I) + HL.eQE.WA (qK I) + HL.cQE.WA (qK I) +
      HL.nQE.WA (qK I) + HL.dQE.WA (qK I) → (2 : ℤ) ^ (qμ I * w) < ((2 ^ κ : ℕ) : ℤ) :=
    fun w hw => lt_of_mul_le_sum hw hκq
  have OQ : HL.QO (qK I) (qμ I) (2 ^ κ) :=
    ⟨hq _ (by omega), hq _ (by omega), hq _ (by omega), hq _ (by omega), hq _ (by omega), hq _ (by omega)⟩
  have BK : HL.KB (qn Θ.cp) (qd Θ.cp) Θ.m₁ I.m (n + 1) (n + 1 + qn Θ.cp + qd Θ.cp + Θ.m₁) := HL.kB_node HI.hmn
  have h := HL.vBlk_HT hO1 H BP BQ OQ BK (lt_of_mul_le_sum (by omega) hκk) (lt_of_mul_le_sum (by omega) hκk)
  exact h


/-! ### The child's blocks -/

/-- The FB block's offset requirement. -/
def fbReq (n : ℕ) : ℕ := Nat.size (HL.fbBig n) * (HL.fbEs.map fun e => e.WA (HL.fbBnd n)).sum

/-- The validity block's offset requirement. -/
def vReq (n : ℕ) : ℕ := (n + 1) * (HL.vldE.WA (n + 1) + HL.zeroE.WA (n + 1))

theorem parseOK_node {n d E A u κ L : ℕ} (hE : E < 2 ^ n) (hA : A < 2 ^ (n * n)) (hdn : d ≤ n) (hu : u < n)
    (hκn : n * n + 3 ≤ κ) (hnL : n < L) : HL.ParseOK n d E A u (2 ^ κ) L := by
  have hκ2 : κ < 2 ^ κ := Nat.lt_two_pow_self
  have hnκ : n < κ := by have := Nat.le_mul_self n; omega
  have hpn : 2 ^ n < 2 ^ κ := Nat.pow_lt_pow_right (by norm_num) hnκ
  have hnn : 2 ^ (n * n) < 2 ^ κ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
  exact ⟨by omega, by omega, hpn, by omega, by have := Nat.le_mul_self n; omega, by omega, hnL⟩

/-- **The hand-off child's block.** -/
theorem coin_chH {n d : ℕ} (hdn : d ≤ n) (c : RegNode n) {κ L : ℕ} (hκn : n * n + 3 ≤ κ) (hnL : n < L)
    (hκf : fbReq n < κ) (hn : 1 ≤ n) :
    HL.HT (2 ^ κ) L (fun σ => HL.PIn n d (encE c.E) (encA c.A) 0 (HL.pull HL.fL HL.gL σ)) HL.hBlk
      (fun τ => τ.s 49 = HL.fbN (resL (encE c.E) n).length (fun p => rdY n d (encE c.E) (encA c.A) (HL.resR (encE c.E) n p)) ∧
        τ.s 50 = HL.fbD (resL (encE c.E) n).length (fun p => rdY n d (encE c.E) (encA c.A) (HL.resR (encE c.E) n p)) ∧
        τ.s 51 = HL.fbNp (resL (encE c.E) n).length (fun p => rdY n d (encE c.E) (encA c.A) (HL.resR (encE c.E) n p)) ∧
        τ.s 52 = HL.fbDp (resL (encE c.E) n).length (fun p => rdY n d (encE c.E) (encA c.A) (HL.resR (encE c.E) n p)))
      (HL.parseS L n + HL.fbCS (HL.fbBnd n) L) := by
  have hm : (resL (encE c.E) n).length ≤ n := HL.resL_len_le _ _
  have BP := parseOK_node (encE_lt c.E) (encA_lt c.A) hdn hn hκn hnL
  have B := HL.fbB_node (N := n) (ys := fun p => rdY n d (encE c.E) (encA c.A) (HL.resR (encE c.E) n p)) hm
    (fun p _ => (rdY_le _ _ _ _ _).trans hdn) (L := L) (by omega)
  have HO : HL.FBO (HL.fbBnd n) (Nat.size (HL.fbBig n)) (2 ^ κ) := fun e he =>
    lt_of_mul_le_sum (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem he)) hκf
  exact HL.hBlk_HT Nat.one_le_two_pow BP B HO

/-- **The BASE child's validity block.** -/
theorem coin_chB {n d : ℕ} (hdn : d ≤ n) (c : RegNode n) {κ L : ℕ} (hκn : n * n + 3 ≤ κ) (hnL : n < L)
    (hκv : vReq n < κ) (hn : 1 ≤ n) :
    HL.HT (2 ^ κ) L (fun σ => HL.PIn n d (encE c.E) (encA c.A) 0 (HL.pull HL.fL HL.gL σ)) HL.vlB
      (fun τ => τ.s 57 = HL.vldV n d (encE c.E) (encA c.A) ∧ τ.s 58 = 0) (HL.vlS (n + 1) L n) := by
  have hm : (resL (encE c.E) n).length ≤ n := HL.resL_len_le _ _
  have BP := parseOK_node (encE_lt c.E) (encA_lt c.A) hdn hn hκn hnL
  have B : HL.VLB (resL (encE c.E) n).length (fun q => rdY n d (encE c.E) (encA c.A) (HL.resR (encE c.E) n q))
      (n + 1) (n + 1) L :=
    ⟨by omega, Nat.lt_two_pow_self.le, by omega, by omega, fun q _ =>
      ((rdY_le _ _ _ _ _).trans hdn).trans (by have := Nat.lt_two_pow_self (n := n + 1); omega)⟩
  exact HL.vlB_HT Nat.one_le_two_pow BP B (lt_of_mul_le_sum (by omega) hκv) (lt_of_mul_le_sum (by omega) hκv)


/-! ### The generic coin at a node -/

theorem isFormula_of_tyCode {t : NodeType} (h : 3 < tyCode t) : t.isFormula = true := by
  cases t <;> simp_all [tyCode, NodeType.isFormula]

/-- The combination block's offset requirement. -/
def cReqG (Θ : FullParams) (V : HL.CVals) : ℕ :=
  (9 * HL.cvSz (qn Θ.Γ) (qd Θ.Γ) V + 9) * ((HL.xGNE (qn Θ.Γ) (qd Θ.Γ)).WA (V.j + 1) +
    (HL.xGDE (qn Θ.Γ) (qd Θ.Γ)).WA (V.j + 1) + HL.rndE.WA (V.j + 1))

/-- The generic coin's operation count. -/
def stG (Θ : FullParams) (c₀ c₁ p₀ : ℕ) {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n))
    (j L : ℕ) : ℕ :=
  ((HL.pE.cb 0 L + 80) + (HL.cpsS HL.loadV + (HL.vS (pI c₀ c₁ p₀ d v u j) (pI c₀ c₁ p₀ d v u j).Kf L
    (qK (pI c₀ c₁ p₀ d v u j)) (n + 1) (qn Θ.cp) (qd Θ.cp) Θ.m₁ + HL.cpsS HL.saveV))) +
  ((HL.cpsS HL.loadT + (((.c 0 : HL.EC).cb 0 L + 80) + (HL.setSB L n (HL.kK Θ.setK n d (HL.mS n (encE v.E)))
      Θ.setK.bd + (HL.cpsS HL.saveT + ((HL.isFE.cb 0 L + 80) + (HL.isHE.cb 0 L + 80)))))) +
    ((30 + max (HL.cpsS HL.loadC + (((.c 0 : HL.EC).cb 0 L + 80) +
        ((if 3 < tcC Θ d v u S then
            HL.fpS (cI c₀ c₁ p₀ d v u S j) (cI c₀ c₁ p₀ d v u S j).Kf L + HL.kS (qn Θ.cp) (qd Θ.cp) Θ.m₁ (n + 1) L
          else 0) + HL.cpsS HL.saveC)))
      (30 + max (HL.cpsS HL.loadH + (((.c 0 : HL.EC).cb 0 L + 80) + ((HL.parseS L n + HL.fbCS (HL.fbBnd n) L) +
          HL.cpsS [(120, 51), (121, 52)])))
        (HL.cpsS HL.loadH + (((.c 0 : HL.EC).cb 0 L + 80) + (HL.vlS (n + 1) L n + HL.cpsS [(120, 57), (121, 58)]))))) +
    (HL.cpsS HL.loadB + ((((HL.xGNE (qn Θ.Γ) (qd Θ.Γ)).cb (j + 1) L + 80) +
      (((HL.xGDE (qn Θ.Γ) (qd Θ.Γ)).cb (j + 1) L + 80) + (HL.rndE.cb (j + 1) L + 80))) + HL.cpsS [(128, 20)]))))

/-- **The generic coin's triple at a node**, for an offset and an array bound above the blocks' requirements. -/
theorem coinG_node (hΘ : Θ.Supported) (hex : Θ.ExactAll) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {n d : ℕ} {v : RegNode n}
    {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S) (j : ℕ) {κ L : ℕ}
    (hκF : (pI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j).κ ≤ κ)
    (hLF : (pI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j).La ≤ L)
    (hκF' : 3 < tcC Θ d v (RegNode.exposed (Θ.rule d) v h) S →
      (cI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j).κ ≤ κ)
    (hLF' : 3 < tcC Θ d v (RegNode.exposed (Θ.rule d) v h) S →
      (cI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j).La ≤ L)
    (hnL : n < L) (hκn : n * n + 3 ≤ κ) (hκq : qReq (pI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j) < κ)
    (hκk : kReq (qn Θ.cp) (qd Θ.cp) Θ.m₁ n < κ) (hκs : kap (Θ.setK.S + 4) n ≤ κ) (hκf : fbReq n < κ)
    (hκv : vReq n < κ) (hκc : cReqG Θ (cvG Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j) < κ)
    (hκj : j + 6 < 2 ^ κ) :
    HL.HT (2 ^ κ) L (fun τ => (cvG Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j).F HL.rIn τ ∧
        HL.CVals.Z HL.rZ τ) (coinPG Θ c₀ c₁ p₀)
      (fun τ => τ.s 128 = (cvG Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j).res)
      (stG Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j L) := by
  set u := RegNode.exposed (Θ.rule d) v h with hu
  set V := cvG Θ c₀ c₁ p₀ d v u S j with hV
  have hO1 : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have hdn : d ≤ n := by have := hc.h2; omega
  have hn : 1 ≤ n := by have := u.2; omega
  have hV0 := Θ.coin_parV hΘ hc₀ hK hc.h2 hc.hne hc.hvis hc.hform u S j hκF hLF hnL hκn hκq hκk
  have hT0 : HL.HT (2 ^ κ) L (HL.SIn n d (encE v.E) (encA v.A) (tvC Θ d v)) (HL.setP Θ.setK)
      (fun σ => σ.s 12 = V.b 0 ∧ σ.s 13 = V.b 1) _ :=
    (Θ.coin_setT hΘ hc.h2 hc.hne hc.hvis hc.hform h hκs hnL).post fun τ h => ⟨h.2.1, h.2.2.1⟩
  -- the child's parts
  have hC : 3 < tcC Θ d v u S → HL.HT (2 ^ κ) L (fun σ => HL.PIn n d (encE (v.expose u S).E)
      (encA (v.expose u S).A) 0 (HL.pull HL.fL HL.gL σ) ∧ σ.s 37 = ((j + 5 : ℕ) : ℤ))
      (HL.cBlk c₀ c₁ p₀ 64 62 (qn Θ.cp) (qd Θ.cp) Θ.m₁)
      (fun σ => σ.s 69 = V.c 0 ∧ σ.s 66 = V.c 1 ∧ σ.s 55 = V.c 2 ∧ σ.s 56 = V.c 3)
      (if 3 < tcC Θ d v u S then
        HL.fpS (cI c₀ c₁ p₀ d v u S j) (cI c₀ c₁ p₀ d v u S j).Kf L + HL.kS (qn Θ.cp) (qd Θ.cp) Θ.m₁ (n + 1) L
      else 0) := by
    intro h3
    rw [if_pos h3]
    set I' := cI c₀ c₁ p₀ d v u S j with hI'
    have HI' : I'.Inp Θ.formC := Θ.nodeI_inp hΘ hc.h2 hc.hne (hc.child_vis Θ hex) (isFormula_of_tyCode h3) hc₀ hK
      (show 0 < n by omega) (j + 5)
    have H' := I'.fpOK_ge HI' (hκF' h3) (hLF' h3)
    have BK : HL.KB (qn Θ.cp) (qd Θ.cp) Θ.m₁ I'.m (n + 1) (n + 1 + qn Θ.cp + qd Θ.cp + Θ.m₁) := HL.kB_node HI'.hmn
    have hc4 : V.c = ![(I'.Fn : ℤ), (I'.Fd : ℤ), HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ I'.m,
        HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ I'.m] := by
      simp only [hV, cvG, cv0, cvC, if_pos h3]; rfl
    rw [hc4]
    exact HL.cBlk_HT hO1 H' BK (lt_of_mul_le_sum (by omega) hκk) (lt_of_mul_le_sum (by omega) hκk)
  have hH : tcC Θ d v u S = 3 → HL.HT (2 ^ κ) L (fun σ => HL.PIn n d (encE (v.expose u S).E)
      (encA (v.expose u S).A) 0 (HL.pull HL.fL HL.gL σ)) HL.hBlk (fun σ => σ.s 51 = V.c 0 ∧ σ.s 52 = V.c 1)
      (HL.parseS L n + HL.fbCS (HL.fbBnd n) L) := by
    intro h3
    have h3' : ¬ 3 < tcC Θ d v u S := by omega
    have hc4 : V.c 0 = (HL.fbNp (cm v u S) (cys d v u S) : ℤ) ∧ V.c 1 = (HL.fbDp (cm v u S) (cys d v u S) : ℤ) := by
      simp only [hV, cvG, cv0, cvC, if_neg h3', if_pos h3]; exact ⟨rfl, rfl⟩
    rw [hc4.1, hc4.2]
    exact (coin_chH hdn (v.expose u S) hκn hnL hκf hn).post fun τ h => ⟨h.2.2.1, h.2.2.2⟩
  have hB : tcC Θ d v u S < 3 → HL.HT (2 ^ κ) L (fun σ => HL.PIn n d (encE (v.expose u S).E)
      (encA (v.expose u S).A) 0 (HL.pull HL.fL HL.gL σ)) HL.vlB (fun σ => σ.s 57 = V.c 0 ∧ σ.s 58 = V.c 1)
      (HL.vlS (n + 1) L n) := by
    intro h3
    have h3' : ¬ 3 < tcC Θ d v u S := by omega
    have h3'' : tcC Θ d v u S ≠ 3 := by omega
    have hc4 : V.c 0 = HL.vldV n d (encE (v.expose u S).E) (encA (v.expose u S).A) ∧ V.c 1 = 0 := by
      simp only [hV, cvG, cv0, cvC, if_neg h3', if_neg h3'']; exact ⟨rfl, rfl⟩
    rw [hc4.1, hc4.2]
    exact coin_chB hdn (v.expose u S) hκn hnL hκv hn
  -- the combination
  have BC := HL.cbG_sizes (qn Θ.Γ) (qd Θ.Γ) V
  have OC : HL.CO (HL.xGNE (qn Θ.Γ) (qd Θ.Γ)) (HL.xGDE (qn Θ.Γ) (qd Θ.Γ)) (V.j + 1)
      (9 * HL.cvSz (qn Θ.Γ) (qd Θ.Γ) V + 9) (2 ^ κ) :=
    ⟨lt_of_mul_le_sum (by omega) hκc, lt_of_mul_le_sum (by omega) hκc, lt_of_mul_le_sum (by omega) hκc⟩
  exact Θ.coinPG_HT c₀ c₁ p₀ d v u S j hO1 hκj hV0 hT0 hC hH hB BC OC


/-! ### The FB-fallback coin at a node -/

/-- The FB coin's combination requirement. -/
def cReqF (Θ : FullParams) (V : HL.CVals) : ℕ :=
  (9 * HL.cvSz (qn Θ.Γ) (qd Θ.Γ) V + 9) * ((HL.xFNE (qd Θ.Γ)).WA (V.j + 1) +
    (HL.xFDE (qn Θ.Γ)).WA (V.j + 1) + HL.rndE.WA (V.j + 1))

/-- The FB coin's operation count. -/
def stF (Θ : FullParams) (c₀ c₁ p₀ : ℕ) {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (j L : ℕ) : ℕ :=
  ((HL.pE.cb 0 L + 80) + (HL.cpsS HL.loadV + (HL.vS (pI c₀ c₁ p₀ d v u j) (pI c₀ c₁ p₀ d v u j).Kf L
    (qK (pI c₀ c₁ p₀ d v u j)) (n + 1) (qn Θ.cp) (qd Θ.cp) Θ.m₁ + HL.cpsS HL.saveV))) +
  ((HL.cpsS HL.loadT + (((.c 0 : HL.EC).cb 0 L + 80) + (HL.setSB L n (HL.kK Θ.setK n d (HL.mS n (encE v.E)))
      Θ.setK.bd + (HL.cpsS HL.saveT + ((HL.isFE.cb 0 L + 80) + (HL.isHE.cb 0 L + 80)))))) +
    ((HL.cpsS HL.loadH + (((.c 0 : HL.EC).cb 0 L + 80) + ((HL.parseS L n + HL.fbCS (HL.fbBnd n) L) +
        HL.cpsS [(120, 49), (121, 50)]))) +
    (HL.cpsS HL.loadB + ((((HL.xFNE (qd Θ.Γ)).cb (j + 1) L + 80) +
      (((HL.xFDE (qn Θ.Γ)).cb (j + 1) L + 80) + (HL.rndE.cb (j + 1) L + 80))) + HL.cpsS [(128, 20)]))))

/-- **The FB-fallback coin's triple at a node.** -/
theorem coinF_node (hΘ : Θ.Supported) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {n d : ℕ} {v : RegNode n}
    {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S) (j : ℕ) {κ L : ℕ}
    (hκF : (pI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j).κ ≤ κ)
    (hLF : (pI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j).La ≤ L)
    (hnL : n < L) (hκn : n * n + 3 ≤ κ) (hκq : qReq (pI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j) < κ)
    (hκk : kReq (qn Θ.cp) (qd Θ.cp) Θ.m₁ n < κ) (hκs : kap (Θ.setK.S + 4) n ≤ κ) (hκf : fbReq n < κ)
    (hκc : cReqF Θ (cvF Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j) < κ) (hκj : j + 6 < 2 ^ κ) :
    HL.HT (2 ^ κ) L (fun τ => (cvF Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j).F HL.rIn τ ∧
        HL.CVals.Z HL.rZ τ) (coinPF Θ c₀ c₁ p₀)
      (fun τ => τ.s 128 = (cvF Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j).res)
      (stF Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j L) := by
  set u := RegNode.exposed (Θ.rule d) v h with hu
  set V := cvF Θ c₀ c₁ p₀ d v u S j with hV
  have hO1 : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
  have hdn : d ≤ n := by have := hc.h2; omega
  have hn : 1 ≤ n := by have := u.2; omega
  have hV0 := Θ.coin_parV hΘ hc₀ hK hc.h2 hc.hne hc.hvis hc.hform u S j hκF hLF hnL hκn hκq hκk
  have hT0 : HL.HT (2 ^ κ) L (HL.SIn n d (encE v.E) (encA v.A) (tvC Θ d v)) (HL.setP Θ.setK)
      (fun σ => σ.s 12 = V.b 0 ∧ σ.s 13 = V.b 1) _ :=
    (Θ.coin_setT hΘ hc.h2 hc.hne hc.hvis hc.hform h hκs hnL).post fun τ h => ⟨h.2.1, h.2.2.1⟩
  have hH : HL.HT (2 ^ κ) L (fun σ => HL.PIn n d (encE (v.expose u S).E) (encA (v.expose u S).A) 0
      (HL.pull HL.fL HL.gL σ)) HL.hBlk (fun σ => σ.s 49 = V.c 0 ∧ σ.s 50 = V.c 1)
      (HL.parseS L n + HL.fbCS (HL.fbBnd n) L) :=
    (coin_chH hdn (v.expose u S) hκn hnL hκf hn).post fun τ h => ⟨h.1, h.2.1⟩
  have BC := HL.cbF_sizes (qn Θ.Γ) (qd Θ.Γ) V
  have OC : HL.CO (HL.xFNE (qd Θ.Γ)) (HL.xFDE (qn Θ.Γ)) (V.j + 1) (9 * HL.cvSz (qn Θ.Γ) (qd Θ.Γ) V + 9) (2 ^ κ) :=
    ⟨lt_of_mul_le_sum (by omega) hκc, lt_of_mul_le_sum (by omega) hκc, lt_of_mul_le_sum (by omega) hκc⟩
  exact Θ.coinPF_HT c₀ c₁ p₀ d v u S j hO1 hκj hV0 hT0 hH BC OC

end

end FullParams

end RegularSampling
