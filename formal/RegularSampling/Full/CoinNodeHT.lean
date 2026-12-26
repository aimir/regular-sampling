/-
  The coin biases' HL programs at a node: the blocks' triples at a common offset.

  For an offset `κ` (`O = 2^κ`) and an array bound `L` above explicit requirements, every block of the coin programs
  has its triple at `(O, L)`: the setup (`coin_setT`), …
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

end

end FullParams

end RegularSampling
