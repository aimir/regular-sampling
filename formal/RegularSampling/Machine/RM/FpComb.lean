/-
  Certified numerics on the machine: the coins' combination blocks (layout `HS 96 24`).

  From the saved values (`BIn`): `x̃ = XN/XD` with
  * the generic coin: `XN = U_N q_D F_d k_D B_D Γ_d`, `XD = U_D q_N Γ_n F_n k_N B_N`, where `U_N/U_D` is the child's
    `U`: `Γ F_p K_m` at formula children (`t_c > 3`), `1/c_FB′` at hand-off children (`t_c = 3`, `0` if `c_FB′ = 0`),
    the BASE count times the validity flag otherwise;
  * the FB coin: `XN = c_D q_D F_d k_D B_D Γ_d`, `XD = c_N q_N Γ_n F_n k_N B_N` (`x_F = 1/(c_FB q U B̃)`);
  then `A = min(2^j, ⌊(2^{j+1} XN + XD)/(2 XD)⌋)` if `XN, XD > 0`, else `0` (`aJ`).
-/
import RegularSampling.Machine.RM.FpCoin

namespace RegularSampling

namespace RM

namespace HL

open Num Finset

/-! ### The values -/

/-- The clamped rounding. -/
def aJ (j : ℕ) (xN xD : ℤ) : ℤ :=
  if 0 < xN then (if 0 < xD then min (2 ^ j) ((2 * 2 ^ j * xN + xD) / (2 * xD)) else 0) else 0

section Vals

variable (Γn Γd : ℕ) (V : CVals)

/-- The child's `U` as a fraction. -/
def ucN : ℤ := if 3 < V.tc then Γn * V.c 0 * V.c 2 else if V.tc = 3 then (if V.c 0 * V.c 1 = 0 then 0 else V.c 1)
  else V.Nc * V.c 0
def ucD : ℤ := if 3 < V.tc then Γd * V.c 1 * V.c 3 else if V.tc = 3 then (if V.c 0 * V.c 1 = 0 then 1 else V.c 0)
  else 1

/-- The generic coin's fraction. -/
def xGN : ℤ := ucN Γn V * V.a 3 * V.a 1 * V.a 5 * V.b 1 * Γd
def xGD : ℤ := ucD Γd V * V.a 2 * Γn * V.a 0 * V.a 4 * V.b 0

/-- The FB coin's fraction. -/
def xFN : ℤ := V.c 1 * V.a 3 * V.a 1 * V.a 5 * V.b 1 * Γd
def xFD : ℤ := V.c 0 * V.a 2 * Γn * V.a 0 * V.a 4 * V.b 0

end Vals

/-! ### The expressions -/

section Ex

variable (Γn Γd : ℕ)

def ucNE : E := qI (ql (qc 3) (qv 12)) (qm (qm (qc Γn) (qv 8)) (qv 10))
  (qI (qe (qv 12) (qc 3)) (qI (qe (qm (qv 8) (qv 9)) (qc 0)) (qc 0) (qv 9)) (qm (qv 13) (qv 8)))
def ucDE : E := qI (ql (qc 3) (qv 12)) (qm (qm (qc Γd) (qv 9)) (qv 11))
  (qI (qe (qv 12) (qc 3)) (qI (qe (qm (qv 8) (qv 9)) (qc 0)) (qc 1) (qv 8)) (qc 1))
def xGNE : E := qm (qm (qm (qm (qm (ucNE Γn) (qv 3)) (qv 1)) (qv 5)) (qv 7)) (qc Γd)
def xGDE : E := qm (qm (qm (qm (qm (ucDE Γd) (qv 2)) (qc Γn)) (qv 0)) (qv 4)) (qv 6)
def xFNE : E := qm (qm (qm (qm (qm (qv 9) (qv 3)) (qv 1)) (qv 5)) (qv 7)) (qc Γd)
def xFDE : E := qm (qm (qm (qm (qm (qv 8) (qv 2)) (qc Γn)) (qv 0)) (qv 4)) (qv 6)

/-- The clamped rounding of `(16)/(17)` at `j = (14)`. -/
def rndE : E := qI (ql (qc 0) (qv 16)) (qI (ql (qc 0) (qv 17))
  (qT (qP (qv 14) (qc 2)) (qT (qdv (qa (qm (qm (qc 2) (qL 0)) (qv 16)) (qv 17)) (qm (qc 2) (qv 17)))
    (qI (ql (qL 1) (qL 0)) (qL 1) (qL 0)))) (qc 0)) (qc 0)

/-- **The combination blocks.** -/
def combG : HS 96 24 := .seq (asgP 16 76 (xGNE Γn Γd)) (.seq (asgP 17 76 (xGDE Γn Γd)) (asgP 20 76 rndE))
def combF : HS 96 24 := .seq (asgP 16 76 (xFNE Γd)) (.seq (asgP 17 76 (xFDE Γn)) (asgP 20 76 rndE))

theorem comb_chk : ∀ e ∈ [xGNE Γn Γd, xGDE Γn Γd, xFNE Γd, xFDE Γn, rndE],
    e.gv 76 = true ∧ e.lc 0 = true ∧ 76 + e.dep ≤ 96 ∧ e.ni = true := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> refine ⟨rfl, rfl, ?_, rfl⟩ <;>
    simp [xGNE, xGDE, xFNE, xFDE, rndE, ucNE, ucDE, qI, ql, qe, qm, qa, qdv, qc, qv, qL, qT, qP, Ex.dep]

end Ex

/-! ### Values of the expressions -/

theorem rndE_ev {σ : St 96 24} {j : ℕ} {xN xD : ℤ} (h14 : σ.s 14 = j) (h16 : σ.s 16 = xN) (h17 : σ.s 17 = xD) :
    rndE.ev [] σ = aJ j xN xD := by
  simp only [rndE, ev_qI, ev_ql, ev_qT, ev_qdv, ev_qa, ev_qm, ev_qP, ev_qc, ev_qv, ev_qL, List.getD_cons_zero,
    List.getD_cons_succ, h14, h16, h17, Int.toNat_natCast, prod_const, card_range, aJ]
  by_cases h1 : 0 < xN
  · by_cases h2 : 0 < xD
    · simp only [h1, h2, if_true, ne_eq, one_ne_zero, not_false_eq_true]
      split_ifs with h3 <;> simp_all [min_def] <;> omega
    · simp [h1, h2]
  · simp [h1]

section EvB

variable {Γn Γd : ℕ} {V : CVals} {σ : St 96 24} (h : BIn V σ)
include h

theorem ucNE_ev : (ucNE Γn).ev [] σ = ucN Γn V := by
  obtain ⟨-, -, -, -, -, -, -, -, h8, h9, h10, -, h12, h13, -⟩ := h
  simp only [ucNE, ev_qI, ev_ql, ev_qe, ev_qm, ev_qc, ev_qv, h8, h9, h10, h12, h13, ucN]
  by_cases e1 : 3 < V.tc
  · rw [if_pos (by simp; exact_mod_cast e1), if_pos e1]
  · rw [if_neg (by simp; omega), if_neg e1]
    by_cases e2 : V.tc = 3
    · rw [if_pos (by simp [e2]), if_pos e2]
      by_cases e3 : V.c 0 * V.c 1 = 0
      · rw [if_pos (by simp [e3]), if_pos e3]
      · rw [if_neg (by simp [e3]), if_neg e3]
    · rw [if_neg (by simp; omega), if_neg e2]

theorem ucDE_ev : (ucDE Γd).ev [] σ = ucD Γd V := by
  obtain ⟨-, -, -, -, -, -, -, -, h8, h9, -, h11, h12, -, -⟩ := h
  simp only [ucDE, ev_qI, ev_ql, ev_qe, ev_qm, ev_qc, ev_qv, h8, h9, h11, h12, ucD]
  by_cases e1 : 3 < V.tc
  · rw [if_pos (by simp; exact_mod_cast e1), if_pos e1]
  · rw [if_neg (by simp; omega), if_neg e1]
    by_cases e2 : V.tc = 3
    · rw [if_pos (by simp [e2]), if_pos e2]
      by_cases e3 : V.c 0 * V.c 1 = 0
      · rw [if_pos (by simp [e3]), if_pos e3]
      · rw [if_neg (by simp [e3]), if_neg e3]
    · rw [if_neg (by simp; omega), if_neg e2]

theorem xGNE_ev : (xGNE Γn Γd).ev [] σ = xGN Γn Γd V := by
  have hu := ucNE_ev (Γn := Γn) h
  obtain ⟨-, h1, -, h3, -, h5, -, h7, -⟩ := h
  simp only [xGNE, ev_qm, ev_qc, ev_qv, hu, h1, h3, h5, h7, xGN]

theorem xGDE_ev : (xGDE Γn Γd).ev [] σ = xGD Γn Γd V := by
  have hu := ucDE_ev (Γd := Γd) h
  obtain ⟨h0, -, h2, -, h4, -, h6, -⟩ := h
  simp only [xGDE, ev_qm, ev_qc, ev_qv, hu, h0, h2, h4, h6, xGD]

theorem xFNE_ev : (xFNE Γd).ev [] σ = xFN Γd V := by
  obtain ⟨-, h1, -, h3, -, h5, -, h7, -, h9, -⟩ := h
  simp only [xFNE, ev_qm, ev_qc, ev_qv, h1, h3, h5, h7, h9, xFN]

theorem xFDE_ev : (xFDE Γn).ev [] σ = xFD Γn V := by
  obtain ⟨h0, -, h2, -, h4, -, h6, -, h8, -⟩ := h
  simp only [xFDE, ev_qm, ev_qc, ev_qv, h0, h2, h4, h6, h8, xFD]

end EvB

/-! ### Side conditions and the blocks -/

/-- The size hypotheses of a combination block. -/
structure CB (Γn Γd : ℕ) (V : CVals) (xN xD : ℤ) (K μ : ℕ) : Prop where
  hμ1 : 1 ≤ μ
  hKμ : K ≤ 2 ^ μ
  hjK : V.j ≤ K
  hc : 3 ≤ 2 ^ μ
  hΓ : Γn ≤ 2 ^ μ ∧ Γd ≤ 2 ^ μ
  ha : ∀ i, |V.a i| ≤ 2 ^ μ
  hb : ∀ i, |V.b i| ≤ 2 ^ μ
  hcc : ∀ i, |V.c i| ≤ 2 ^ μ
  htc : V.tc ≤ 2 ^ μ
  hNc : V.Nc ≤ 2 ^ μ
  hx : |xN| ≤ 2 ^ μ ∧ |xD| ≤ 2 ^ μ

section Sd

variable {Γn Γd : ℕ} {V : CVals} {xN xD : ℤ} {K μ L : ℕ} {σ : St 96 24} (h : BIn V σ)
  (B : CB Γn Γd V xN xD K μ)
include h B

theorem cb_lits : |(0 : ℤ)| ≤ 2 ^ μ ∧ |(1 : ℤ)| ≤ 2 ^ μ ∧ |(2 : ℤ)| ≤ 2 ^ μ ∧ |(3 : ℤ)| ≤ 2 ^ μ := by
  have := B.hc
  refine ⟨by simp, ?_, ?_, ?_⟩ <;> rw [abs_of_pos (by norm_num)] <;> exact_mod_cast (show _ ≤ 2 ^ μ by omega)

theorem ucNE_sd : (ucNE Γn).Sd L K μ [] σ := by
  obtain ⟨l0, -, -, l3⟩ := cb_lits h B
  obtain ⟨-, -, -, -, -, -, -, -, h8, h9, h10, -, h12, h13, -⟩ := h
  simp only [ucNE, Sd_qI, Sd_ql, Sd_qe, Sd_qm, Sd_qc, Sd_qv, h8, h9, h10, h12, h13]
  exact ⟨⟨l3, leaf_nat B.htc⟩, fun _ => ⟨⟨leaf_nat B.hΓ.1, B.hcc 0⟩, B.hcc 2⟩, fun _ => ⟨⟨leaf_nat B.htc, l3⟩,
    fun _ => ⟨⟨⟨B.hcc 0, B.hcc 1⟩, l0⟩, fun _ => l0, fun _ => B.hcc 1⟩, fun _ => ⟨leaf_nat B.hNc, B.hcc 0⟩⟩⟩

theorem ucDE_sd : (ucDE Γd).Sd L K μ [] σ := by
  obtain ⟨l0, l1, -, l3⟩ := cb_lits h B
  obtain ⟨-, -, -, -, -, -, -, -, h8, h9, -, h11, h12, -, -⟩ := h
  simp only [ucDE, Sd_qI, Sd_ql, Sd_qe, Sd_qm, Sd_qc, Sd_qv, h8, h9, h11, h12]
  exact ⟨⟨l3, leaf_nat B.htc⟩, fun _ => ⟨⟨leaf_nat B.hΓ.2, B.hcc 1⟩, B.hcc 3⟩, fun _ => ⟨⟨leaf_nat B.htc, l3⟩,
    fun _ => ⟨⟨⟨B.hcc 0, B.hcc 1⟩, l0⟩, fun _ => l1, fun _ => B.hcc 0⟩, fun _ => l1⟩⟩

theorem xGNE_sd : (xGNE Γn Γd).Sd L K μ [] σ := by
  have hu := ucNE_sd h B (L := L)
  obtain ⟨-, h1, -, h3, -, h5, -, h7, -⟩ := h
  simp only [xGNE, Sd_qm, Sd_qc, Sd_qv, h1, h3, h5, h7]
  exact ⟨⟨⟨⟨⟨hu, B.ha 3⟩, B.ha 1⟩, B.ha 5⟩, B.hb 1⟩, leaf_nat B.hΓ.2⟩

theorem xGDE_sd : (xGDE Γn Γd).Sd L K μ [] σ := by
  have hu := ucDE_sd h B (L := L)
  obtain ⟨h0, -, h2, -, h4, -, h6, -⟩ := h
  simp only [xGDE, Sd_qm, Sd_qc, Sd_qv, h0, h2, h4, h6]
  exact ⟨⟨⟨⟨⟨hu, B.ha 2⟩, leaf_nat B.hΓ.1⟩, B.ha 0⟩, B.ha 4⟩, B.hb 0⟩

theorem xFNE_sd : (xFNE Γd).Sd L K μ [] σ := by
  obtain ⟨-, h1, -, h3, -, h5, -, h7, -, h9, -⟩ := h
  simp only [xFNE, Sd_qm, Sd_qc, Sd_qv, h1, h3, h5, h7, h9]
  exact ⟨⟨⟨⟨⟨B.hcc 1, B.ha 3⟩, B.ha 1⟩, B.ha 5⟩, B.hb 1⟩, leaf_nat B.hΓ.2⟩

theorem xFDE_sd : (xFDE Γn).Sd L K μ [] σ := by
  obtain ⟨h0, -, h2, -, h4, -, h6, -, h8, -⟩ := h
  simp only [xFDE, Sd_qm, Sd_qc, Sd_qv, h0, h2, h4, h6, h8]
  exact ⟨⟨⟨⟨⟨B.hcc 0, B.ha 2⟩, leaf_nat B.hΓ.1⟩, B.ha 0⟩, B.ha 4⟩, B.hb 0⟩

theorem rndE_sd (h16 : σ.s 16 = xN) (h17 : σ.s 17 = xD) : rndE.Sd L K μ [] σ := by
  obtain ⟨l0, -, l2, -⟩ := cb_lits h B
  have h14 := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hjK := B.hjK
  simp only [rndE, Sd_qI, Sd_ql, Sd_qT, Sd_qdv, Sd_qa, Sd_qm, Sd_qP, Sd_qc, Sd_qv, Sd_qL, ev_ql, ev_qc, ev_qv, ev_qm,
    h14, h16, h17, Int.toNat_natCast]
  refine ⟨⟨l0, B.hx.1⟩, fun _ => ⟨⟨l0, B.hx.2⟩, fun hD => ⟨⟨leaf_nat (le_trans hjK B.hKμ), hjK, fun _ _ => l2⟩,
    ⟨⟨⟨⟨l2, trivial⟩, B.hx.1⟩, B.hx.2⟩, ⟨l2, B.hx.2⟩, ?_⟩, ⟨trivial, trivial⟩, fun _ => trivial, fun _ => trivial⟩,
    fun _ => l0⟩, fun _ => l0⟩
  have : (0 : ℤ) < xD := by by_contra hc; exact hD (if_neg hc)
  omega

end Sd

/-- The bounds on `O` for a combination block. -/
def CO (eN eD : E) (K μ O : ℕ) : Prop :=
  (2 : ℤ) ^ (μ * eN.WA K) < O ∧ (2 : ℤ) ^ (μ * eD.WA K) < O ∧ (2 : ℤ) ^ (μ * rndE.WA K) < O

/-- A combination block from its two fractions' expressions. -/
theorem comb_HT {O L K μ : ℕ} (hO1 : 1 ≤ O) {V : CVals} {eN eD : E} {xN xD : ℤ} {Γn Γd : ℕ}
    (B : CB Γn Γd V xN xD K μ) (HO : CO eN eD K μ O)
    (gN : eN.gv 76 = true ∧ eN.lc 0 = true ∧ 76 + eN.dep ≤ 96 ∧ eN.ni = true)
    (gD : eD.gv 76 = true ∧ eD.lc 0 = true ∧ 76 + eD.dep ≤ 96 ∧ eD.ni = true)
    (hN : ∀ σ, BIn V σ → eN.Sd L K μ [] σ ∧ eN.ev [] σ = xN)
    (hD : ∀ σ, BIn V σ → eD.Sd L K μ [] σ ∧ eD.ev [] σ = xD) :
    HT O L (BIn V) (.seq (asgP 16 76 eN) (.seq (asgP 17 76 eD) (asgP 20 76 rndE)))
      (fun σ => σ.s 20 = aJ V.j xN xD) ((eN.cb K L + 80) + ((eD.cb K L + 80) + (rndE.cb K L + 80))) := by
  obtain ⟨-, -, -, -, ⟨rg, rl, rd, rn⟩⟩ : _ ∧ _ ∧ _ ∧ _ ∧
      (rndE.gv 76 = true ∧ rndE.lc 0 = true ∧ 76 + rndE.dep ≤ 96 ∧ rndE.ni = true) :=
    ⟨trivial, trivial, trivial, trivial, comb_chk 0 0 rndE (by simp)⟩
  have kB : ∀ x : Fin 96, 15 ≤ x.val → ∀ σ τ : St 96 24, BIn V σ →
      (∀ y : Fin 96, y.val < 76 → y ≠ x → τ.s y = σ.s y) → τ.A = σ.A → BIn V τ := by
    intro x hx σ τ h hs _
    have e : ∀ y : Fin 96, y.val < 15 → τ.s y = σ.s y := fun y hy => hs y (by omega) (fun e => by subst e; omega)
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
    exact ⟨(e 0 (by decide)).trans h0, (e 1 (by decide)).trans h1, (e 2 (by decide)).trans h2,
      (e 3 (by decide)).trans h3, (e 4 (by decide)).trans h4, (e 5 (by decide)).trans h5,
      (e 6 (by decide)).trans h6, (e 7 (by decide)).trans h7, (e 8 (by decide)).trans h8,
      (e 9 (by decide)).trans h9, (e 10 (by decide)).trans h10, (e 11 (by decide)).trans h11,
      (e 12 (by decide)).trans h12, (e 13 (by decide)).trans h13, (e 14 (by decide)).trans h14⟩
  have a1 := asg_HT hO1 76 K 76 16 eN (BIn V) (BIn V) xN gN.1 gN.2.1 le_rfl gN.2.2.1
    (fun σ h => ⟨Ex.ok_of_sdW gN.2.2.2 B.hμ1 (Ex.envB0 μ) B.hKμ (hN σ h).1 (Ex.envZ0 μ) HO.1, (hN σ h).2, h⟩)
    (kB 16 (by decide))
  have a2 := asg_HT hO1 76 K 76 17 eD (fun σ => BIn V σ ∧ σ.s 16 = xN) (fun σ => BIn V σ ∧ σ.s 16 = xN) xD gD.1
    gD.2.1 le_rfl gD.2.2.1
    (fun σ h => ⟨Ex.ok_of_sdW gD.2.2.2 B.hμ1 (Ex.envB0 μ) B.hKμ (hD σ h.1).1 (Ex.envZ0 μ) HO.2.1, (hD σ h.1).2, h⟩)
    (fun σ τ h hs hA => ⟨kB 17 (by decide) σ τ h.1 hs hA, (hs 16 (by decide) (by decide)).trans h.2⟩)
  have a3 := asg_HT (L := L) hO1 76 K 76 20 rndE (fun σ => (BIn V σ ∧ σ.s 16 = xN) ∧ σ.s 17 = xD) (fun _ => True)
    (aJ V.j xN xD) rg rl le_rfl rd
    (fun σ h => ⟨Ex.ok_of_sdW rn B.hμ1 (Ex.envB0 μ) B.hKμ (rndE_sd h.1.1 B h.1.2 h.2) (Ex.envZ0 μ) HO.2.2,
      rndE_ev h.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h.1.2 h.2, trivial⟩) (fun _ _ _ _ _ => trivial)
  exact (HT.seq hO1 a1 (HT.seq hO1 a2 a3)).post fun σ h => h.2

/-- **The generic coin's combination block.** -/
theorem combG_HT {O L K μ : ℕ} (hO1 : 1 ≤ O) {V : CVals} {Γn Γd : ℕ}
    (B : CB Γn Γd V (xGN Γn Γd V) (xGD Γn Γd V) K μ) (HO : CO (xGNE Γn Γd) (xGDE Γn Γd) K μ O) :
    HT O L (BIn V) (combG Γn Γd) (fun σ => σ.s 20 = aJ V.j (xGN Γn Γd V) (xGD Γn Γd V))
      (((xGNE Γn Γd).cb K L + 80) + (((xGDE Γn Γd).cb K L + 80) + (rndE.cb K L + 80))) :=
  comb_HT hO1 B HO (comb_chk Γn Γd _ (by simp)) (comb_chk Γn Γd _ (by simp))
    (fun σ h => ⟨xGNE_sd h B, xGNE_ev h⟩) (fun σ h => ⟨xGDE_sd h B, xGDE_ev h⟩)

/-- **The FB coin's combination block.** -/
theorem combF_HT {O L K μ : ℕ} (hO1 : 1 ≤ O) {V : CVals} {Γn Γd : ℕ}
    (B : CB Γn Γd V (xFN Γd V) (xFD Γn V) K μ) (HO : CO (xFNE Γd) (xFDE Γn) K μ O) :
    HT O L (BIn V) (combF Γn Γd) (fun σ => σ.s 20 = aJ V.j (xFN Γd V) (xFD Γn V))
      (((xFNE Γd).cb K L + 80) + (((xFDE Γn).cb K L + 80) + (rndE.cb K L + 80))) :=
  comb_HT hO1 B HO (comb_chk Γn Γd _ (by simp)) (comb_chk Γn Γd _ (by simp))
    (fun σ h => ⟨xFNE_sd h B, xFNE_ev h⟩) (fun σ h => ⟨xFDE_sd h B, xFDE_ev h⟩)

end HL

end RM

end RegularSampling
