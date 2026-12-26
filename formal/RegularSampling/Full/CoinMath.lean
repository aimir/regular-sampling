/-
  The coin biases' programs: the computed numerators approximate `2^j x`.

  Positivity facts (`qp_pos'`, `kNkD_pos`, `Γ`), the BASE child's flag and count (`vld_count`: `N_c · flag` is the
  number of completions), and the per-type bias estimates.
-/
import RegularSampling.Full.CoinGlue
import RegularSampling.Full.KGlue
import RegularSampling.Full.FBGlue
import RegularSampling.Full.BaseGlue

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp Num Finset BaseNode BaseCount

noncomputable section

variable (Θ : FullParams)

/-! ### Positivity -/

theorem qp_pos' {n d : ℕ} {v : RegNode n} {u : Fin n} {S : Finset (Fin n)} (hS : S ∈ v.nbhds d u) :
    0 < qp d v u S := by
  have hw : ∀ j, 0 < weight d v j := fun j => Real.exp_pos _
  have hE : 0 ≤ ((((v.cands d u).sort (· ≤ ·)).map (weight d v) : Multiset ℝ)).esymm (v.resDeg d u) :=
    Rand.esymm_nonneg _ (fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact (hw j).le) _
  have hc0 : (0 : ℝ) < (v.nbhds d u).card := by exact_mod_cast (Finset.card_pos.2 ⟨S, hS⟩)
  simp only [qp, hS, ↓reduceIte]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (by norm_num) (div_nonneg (Finset.prod_nonneg fun j _ => (hw j).le) hE)) (by positivity)

theorem Γ_pos (hΘ : Θ.Supported) : 0 < Θ.Γ := by have := hΘ.2.2.2.2.1; linarith

theorem Γn_pos (hΘ : Θ.Supported) : 0 < qn Θ.Γ := qn_pos _ (Θ.Γ_pos hΘ)

theorem Γ_eq (hΘ : Θ.Supported) : ((qn Θ.Γ : ℝ) / (qd Θ.Γ : ℝ)) = (Θ.Γ : ℝ) := by
  have := q_eq Θ.Γ (Θ.Γ_pos hΘ).le
  have e : ((Θ.Γ : ℚ) : ℝ) = (((qn Θ.Γ : ℚ) / (qd Θ.Γ : ℚ) : ℚ) : ℝ) := by rw [← this]
  rw [e]; push_cast; rfl

/-- **The `K_m` factors are positive.** -/
theorem kNkD_pos (hΘ : Θ.Supported) (m : ℕ) :
    0 < HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ m ∧ 0 < HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ m := by
  obtain ⟨-, -, -, -, -, hcp, hcube, -, -⟩ := hΘ
  set a := qn Θ.cp
  set b := qd Θ.cp
  have hb : 0 < b := qd_pos _
  have ha : 0 < a := qn_pos _ (by linarith)
  have hcpab : (a : ℚ) / b = Θ.cp := Θ.cp_eq (by linarith)
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hab : (a : ℚ) = Θ.cp * b := by rw [← hcpab]; field_simp
  have hm1 : 1 ≤ Θ.m₁ := by
    by_contra h0
    have : Θ.m₁ = 0 := by omega
    rw [this] at hcube; norm_num at hcube; linarith
  have hfac : ∀ i : ℕ, 0 < HL.kfN a b (Θ.m₁ + 1 + i) ∧ 0 < HL.kfD a b (Θ.m₁ + 1 + i) := by
    intro i
    set k := Θ.m₁ + 1 + i with hk
    have hk1 : (1 : ℤ) ≤ (k : ℤ) - 1 := by rw [hk]; push_cast; omega
    have hkq : ((Θ.m₁ : ℚ)) ≤ (k : ℚ) - 1 := by rw [hk]; push_cast; linarith [(Nat.cast_nonneg i : (0 : ℚ) ≤ i)]
    have hcubeq : (Θ.m₁ : ℚ) ^ 3 ≤ ((k : ℚ) - 1) ^ 3 := pow_le_pow_left₀ (by positivity) hkq 3
    have hD : (a : ℚ) < b * ((k : ℚ) - 1) * ((k : ℚ) - 1) * ((k : ℚ) - 1) := by
      have h1 : (b : ℚ) * (2 * Θ.cp) ≤ b * ((k : ℚ) - 1) ^ 3 := by
        apply mul_le_mul_of_nonneg_left (hcube.trans hcubeq) hbq.le
      have hcp0 : (0 : ℚ) < Θ.cp := by linarith
      nlinarith
    have hDz : (a : ℤ) < b * ((k : ℤ) - 1) * ((k : ℤ) - 1) * ((k : ℤ) - 1) := by exact_mod_cast hD
    have hbz : (0 : ℤ) < b := by exact_mod_cast hb
    have hkz : (0 : ℤ) < k := by omega
    constructor
    · unfold HL.kfN; positivity
    · unfold HL.kfD
      have : (0 : ℤ) < b * ((k : ℤ) - 1) * ((k : ℤ) - 1) * ((k : ℤ) - 1) - a := by linarith
      positivity
  exact ⟨Finset.prod_pos fun i _ => (hfac i).1, Finset.prod_pos fun i _ => (hfac i).2⟩


/-! ### The BASE child's flag and count -/

section Base

variable {n d : ℕ} {c : RegNode n}

/-- The table's entry is the count whenever every degree is below `m`. -/
theorem count_enc' (hv : c.Consistent d) (hz : ∀ a, ypos c d a < c.m) (hdn : d ≤ n) :
    lkV n d (encE c.E) (encA c.A) = (c.completions d).card := by
  unfold lkV
  rw [setM_enc, setY_enc, code_enc hdn, tab_tval rfl _ (code_lt_four _ hz) (by rw [dlen_code _ hz]),
    tval_code _ hz le_rfl, card_completions hv]

/-- **The BASE child's count times its flag is the number of completions.** -/
theorem vld_count (hv : c.Consistent d) (hdn : d ≤ n) :
    (lkV n d (encE c.E) (encA c.A) : ℤ) * HL.vldV n d (encE c.E) (encA c.A) = (c.completions d).card := by
  have hm : (resL (encE c.E) n).length = c.m := mOf_enc c
  have hy : ∀ q (hq : q < c.m), rdY n d (encE c.E) (encA c.A) (HL.resR (encE c.E) n q) = ypos c d ⟨q, hq⟩ :=
    fun q hq => yS_enc c ⟨q, hq⟩
  by_cases hz : ∀ a, ypos c d a < c.m
  · have h1 : HL.vldV n d (encE c.E) (encA c.A) = 1 := by
      unfold HL.vldV
      refine Finset.prod_eq_one fun q hq => ?_
      rw [hm] at hq ⊢
      have hq' := mem_range.1 hq
      rw [hy q hq', if_pos (by exact_mod_cast hz ⟨q, hq'⟩)]
    rw [h1, mul_one, count_enc' hv hz hdn]
  · push_neg at hz
    obtain ⟨a, ha⟩ := hz
    have h0 : HL.vldV n d (encE c.E) (encA c.A) = 0 := by
      unfold HL.vldV
      refine Finset.prod_eq_zero (i := a.val) (by rw [hm]; exact mem_range.2 a.2) ?_
      rw [hy a.val a.2, hm, if_neg (by push_cast; exact_mod_cast not_lt.2 ha)]
    have hc : (c.completions d).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro G hG
      have := ypos_lt hv ⟨G, hG⟩ a
      omega
    rw [h0, hc]; simp

end Base


/-! ### The parent's values -/

theorem Fp_node_pos (hΘ : Θ.Supported) {n d : ℕ} (h2 : 2 * d ≤ n - 1) (hne : (regAdj n d).Nonempty) {w : RegNode n}
    (hvis : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) w) (hform : (Θ.nodeType d w).isFormula = true) :
    0 < Fp d w := by
  obtain ⟨-, -, ht⟩ := formula_node_facts Θ hΘ h2 hne hvis hform
  have hm7 := Θ.formula_m7 hΘ hform
  set I := nodeI 0 0 0 d w 0 0 with hI
  have hIm : I.m = w.m := mOf_enc w
  have ht' : IM.Tame Θ.formC I.yF := tame_cast (mOf_enc w) (fun q => yOf_enc w d q) ht
  have e : Fp d w = (IM.formulaF (IM.completeHost I.m) I.yF (IM.betaStar I.yF) I.ℓ₀ I.r₀).re := by
    unfold Fp
    rw [ell0_eq]
    exact (formulaF_cast (mOf_enc w) (fun q => yOf_enc w d q) 64 62).symm
  rw [e]; exact Num.Fp_pos (hIm ▸ hm7) ht' _ _

theorem Kfac_eq (hΘ : Θ.Supported) (m : ℕ) :
    (Θ.Kfac m : ℝ) = (HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ m : ℝ) / HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ m := by
  obtain ⟨-, -, -, -, -, hcp, hcube, -, -⟩ := hΘ
  have hm1 : 1 ≤ Θ.m₁ := by
    by_contra h0
    have : Θ.m₁ = 0 := by omega
    rw [this] at hcube; norm_num at hcube; linarith
  have h := Θ.Kfac_mach hcp hm1 hcube m
  have : ((Θ.Kfac m : ℚ) : ℝ) = (((HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ m : ℚ) / HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ m : ℚ) : ℝ) := by
    rw [h]
  rw [this]; push_cast; rfl

/-- **The parent's values at a coin**: positive, `K_m` and `B̃` exact, `F_p` and `q(S)` within their errors. -/
theorem coin_parent (hΘ : Θ.Supported) (hex : Θ.ExactAll) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {n d : ℕ} {v : RegNode n}
    {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S) (j : ℕ) (cc : Fin 4 → ℤ) (res : ℤ) :
    (∀ i, 0 < (cv0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j cc res).a i) ∧
    (∀ i, 0 < (cv0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j cc res).b i) ∧
    ((cv0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j cc res).a 4 : ℝ) /
      (cv0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j cc res).a 5 = Θ.Kfac v.m ∧
    ((cv0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j cc res).b 0 : ℝ) /
      (cv0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j cc res).b 1 =
        Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h) ∧
    Θ.Ureal d v = (Θ.Γ : ℝ) * Fp d v * Θ.Kfac v.m ∧ 0 < Fp d v ∧ 0 < qp d v (RegNode.exposed (Θ.rule d) v h) S ∧
    0 < Θ.Ureal d v ∧ (2 : ℚ) ≤ Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h) ∧
    lerr (((cv0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j cc res).a 0 : ℝ) /
      (cv0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j cc res).a 1) (Fp d v) ≤ (1 / 2) ^ (j + 5) ∧
    lerr (((cv0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j cc res).a 2 : ℝ) /
      (cv0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j cc res).a 3) (qp d v (RegNode.exposed (Θ.rule d) v h) S) ≤
      2 * (v.resDeg d (RegNode.exposed (Θ.rule d) v h)) *
        (2 * (1 / 2) ^ (j + 5 + (pI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j).Lf)) ∧
    4 * v.resDeg d (RegNode.exposed (Θ.rule d) v h) ≤ 2 ^ (pI c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) j).Lf := by
  set u := RegNode.exposed (Θ.rule d) v h with hu
  set I := pI c₀ c₁ p₀ d v u j with hI
  have hS : S ∈ v.nbhds d u := hc.mem_nbhds Θ hex
  obtain ⟨hFn, hFd, hFerr⟩ := Θ.fp_node hΘ hc.h2 hc.hne hc.hvis hc.hform hc₀ hK u (j + 5)
  obtain ⟨hq0, hqerr⟩ := Θ.q_node hΘ hc.h2 hc.hne hc.hvis hc.hform (c₁ := c₁) (p₀ := p₀) hc₀ hS (j + 5)
  have hqN : 0 < HL.qNv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) I.w (encE S) ∧
      0 < HL.qDv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) I.w (encE S) := by
    rcases div_pos_iff.1 hq0 with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · exact absurd h1 (not_lt.2 (Nat.cast_nonneg _))
  have hk := Θ.kNkD_pos hΘ I.m
  have hIm : I.m = v.m := mOf_enc v
  obtain ⟨-, hcond⟩ := Θ.formula_conds d v hc.hform (hex n d hc.h2 hc.hne v hc.hvis)
  have hUv : 0 < Θ.Ureal d v := by
    have := hc.hU; unfold FullParams.U at this; exact ENNReal.ofReal_pos.1 this
  obtain ⟨hB2, -⟩ := hcond hUv h
  obtain ⟨hbN, hbD⟩ := Θ.btilde_num_den v hΘ hc.h2 hc.hform h (tyCode (Θ.nodeType d v)) u (Θ.uS_eq v hΘ hc.h2 hc.hform h)
  have hBpos : (0 : ℚ) < Θ.Btilde d v u := by linarith
  have hnum : 0 < (Θ.Btilde d v u).num := Rat.num_pos.2 hBpos
  have hFp := Θ.Fp_node_pos hΘ hc.h2 hc.hne hc.hvis hc.hform
  have hKv : (0 : ℝ) < Θ.Kfac v.m := by
    rw [Θ.Kfac_eq hΘ, ← hIm]
    have := hk.1; have := hk.2
    have h1 : (0 : ℝ) < HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ I.m := by exact_mod_cast hk.1
    have h2 : (0 : ℝ) < HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ I.m := by exact_mod_cast hk.2
    positivity
  have hΓ : (0 : ℝ) < Θ.Γ := by exact_mod_cast Θ.Γ_pos hΘ
  have hUeq : Θ.Ureal d v = (Θ.Γ : ℝ) * Fp d v * Θ.Kfac v.m := by
    rw [ExactDesign.Ureal_formula Θ hc.hform]; exact max_eq_right (by positivity)
  have hres : v.resDeg d u ≤ v.m := resDeg_le_m hS
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_, hUeq, hFp, qp_pos' hS, hUv, hB2, hFerr, hqerr, ?_⟩
  · fin_cases i
    · show (0 : ℤ) < (I.Fn : ℤ); exact_mod_cast hFn
    · show (0 : ℤ) < (I.Fd : ℤ); exact_mod_cast hFd
    · show (0 : ℤ) < (HL.qNv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) I.w (encE S) : ℤ)
      exact_mod_cast hqN.1
    · show (0 : ℤ) < (HL.qDv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) I.w (encE S) : ℤ)
      exact_mod_cast hqN.2
    · exact hk.1
    · exact hk.2
  · fin_cases i
    · show (0 : ℤ) < ((Θ.setK.bn * HL.tS Θ.setK n d (encE v.E) (encA v.A) (tvC Θ d v) /
        HL.gS Θ.setK n d (encE v.E) (encA v.A) (tvC Θ d v) : ℕ) : ℤ)
      rw [← hbN]; exact_mod_cast (show 0 < (Θ.Btilde d v u).num.toNat by omega)
    · show (0 : ℤ) < ((Θ.setK.bd / HL.gS Θ.setK n d (encE v.E) (encA v.A) (tvC Θ d v) : ℕ) : ℤ)
      rw [← hbD]; exact_mod_cast (Θ.Btilde d v u).den_pos
  · show ((HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ I.m : ℤ) : ℝ) / (HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ I.m : ℤ) = Θ.Kfac v.m
    rw [Θ.Kfac_eq hΘ, hIm]
  · show (((Θ.setK.bn * HL.tS Θ.setK n d (encE v.E) (encA v.A) (tvC Θ d v) /
        HL.gS Θ.setK n d (encE v.E) (encA v.A) (tvC Θ d v) : ℕ) : ℤ) : ℝ) /
        (((Θ.setK.bd / HL.gS Θ.setK n d (encE v.E) (encA v.A) (tvC Θ d v) : ℕ) : ℤ) : ℝ) = (Θ.Btilde d v u : ℝ)
    rw [← hbN, ← hbD, Rat.cast_def]
    have : (((Θ.Btilde d v u).num.toNat : ℤ) : ℝ) = ((Θ.Btilde d v u).num : ℝ) := by
      rw [Int.toNat_of_nonneg hnum.le]
    push_cast at this ⊢
    rw [this]
  · have h1 : I.m < 2 ^ I.m := Nat.lt_two_pow_self
    have h2 : 2 ^ (I.m + 2) ≤ 2 ^ I.Lf := Nat.pow_le_pow_right (by norm_num) (by show I.m + 2 ≤ I.p₀ * I.m + I.c₁ + I.m + 6; omega)
    rw [pow_add] at h2
    omega

end

end FullParams

end RegularSampling
