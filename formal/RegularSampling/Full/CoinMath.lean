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

/-! ### The generic coin's result -/

/-- The generic coin's values with the result register cleared. -/
abbrev cvG0 (c₀ c₁ p₀ : ℕ) {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) (j : ℕ) : HL.CVals :=
  cv0 Θ c₀ c₁ p₀ d v u S j (cvC Θ c₀ c₁ p₀ d v u S j) 0

/-- **Rounding the generic coin's fraction**: from the child's estimate to `|aJ − 2^j x| ≤ 1`. -/
theorem round_G (hΘ : Θ.Supported) {V : HL.CVals} (ha : ∀ i, 0 < V.a i) (hb : ∀ i, 0 < V.b i)
    {U q Fv Kv Bt : ℝ} (hq : 0 < q) (hFv : 0 < Fv) (hK : (V.a 4 : ℝ) / V.a 5 = Kv)
    (hB : (V.b 0 : ℝ) / V.b 1 = Bt) (hKv : 0 < Kv) (hBt : 0 < Bt) (hx1 : U ≤ q * ((Θ.Γ : ℝ) * Fv * Kv) * Bt)
    (j k L : ℕ) (hk : 4 * k ≤ 2 ^ L)
    (hF : lerr ((V.a 0 : ℝ) / V.a 1) Fv ≤ (1 / 2) ^ (j + 5))
    (hQ : lerr ((V.a 2 : ℝ) / V.a 3) q ≤ 2 * k * (2 * (1 / 2) ^ (j + 5 + L)))
    (hU : (U = 0 ∧ HL.ucN (qn Θ.Γ) V ≤ 0) ∨
      (0 < U ∧ 0 < HL.ucN (qn Θ.Γ) V ∧ 0 < HL.ucD (qd Θ.Γ) V ∧
        lerr ((HL.ucN (qn Θ.Γ) V : ℝ) / HL.ucD (qd Θ.Γ) V) U ≤ (1 / 2) ^ (j + 5))) :
    |(HL.aJ j (HL.xGN (qn Θ.Γ) (qd Θ.Γ) V) (HL.xGD (qn Θ.Γ) (qd Θ.Γ) V) : ℝ) -
      2 ^ j * (U / (q * ((Θ.Γ : ℝ) * Fv * Kv) * Bt))| ≤ 1 := by
  have hΓn := Θ.Γn_pos hΘ
  have hΓd : 0 < qd Θ.Γ := qd_pos _
  have hΓ : (0 : ℝ) < Θ.Γ := by exact_mod_cast Θ.Γ_pos hΘ
  have hden : 0 < q * ((Θ.Γ : ℝ) * Fv * Kv) * Bt := by positivity
  rcases hU with ⟨hU0, hN⟩ | ⟨hU0, hN, hD, hl⟩
  · rw [hU0, zero_div]
    exact HL.aJ_zero j _ (xGN_nonpos hΓd ha hb hN)
  · have hx0 : 0 < U / (q * ((Θ.Γ : ℝ) * Fv * Kv) * Bt) := div_pos hU0 hden
    have hx1' : U / (q * ((Θ.Γ : ℝ) * Fv * Kv) * Bt) ≤ 1 := (div_le_one hden).2 hx1
    refine HL.aJ_approx hx0 hx1' (xGN_pos hΓd ha hb hN) (xGD_pos hΓn ha hb hD) j ?_
    rw [xG_ratio hΓn hΓd ha hb hD]
    have hUt : (0 : ℝ) < (HL.ucN (qn Θ.Γ) V : ℝ) / HL.ucD (qd Θ.Γ) V := by
      have : (0 : ℝ) < HL.ucN (qn Θ.Γ) V := by exact_mod_cast hN
      have : (0 : ℝ) < HL.ucD (qd Θ.Γ) V := by exact_mod_cast hD
      positivity
    have h := coin_lerr hΓn hΓd ha hb hUt hU0 hq hFv hK hB
    rw [Θ.Γ_eq hΘ] at h
    have hb' := lerr_budget j k L hk
    linarith

omit Θ in
/-- At a BASE-type child the estimate is exact: `N_c · flag` completions. -/
theorem base_est {n d : ℕ} {c : RegNode n} (hcons : c.Consistent d) (hdn : d ≤ n) {t : ℕ} (ht : t < 2)
    (V : HL.CVals) (hV : V.tc = t) (hNc : V.Nc = ncV n d c t) (hcc : V.c 0 = HL.vldV n d (encE c.E) (encA c.A))
    {U : ℝ} (hU : U = (c.completions d).card) (j Γn Γd : ℕ) :
    (U = 0 ∧ HL.ucN Γn V ≤ 0) ∨ (0 < U ∧ 0 < HL.ucN Γn V ∧ 0 < HL.ucD Γd V ∧
      lerr ((HL.ucN Γn V : ℝ) / HL.ucD Γd V) U ≤ (1 / 2) ^ (j + 5)) := by
  have hN : HL.ucN Γn V = (c.completions d).card := by
    unfold HL.ucN
    rw [if_neg (by omega), if_neg (by omega), hNc, ncV, if_pos ht, hcc]
    exact vld_count hcons hdn
  have hD : HL.ucD Γd V = 1 := by unfold HL.ucD; rw [if_neg (by omega), if_neg (by omega)]
  rcases Nat.eq_zero_or_pos (c.completions d).card with h0 | h0
  · left; rw [hU, hN, h0]; simp
  · right
    refine ⟨by rw [hU]; exact_mod_cast h0, by rw [hN]; exact_mod_cast h0, by rw [hD]; norm_num, ?_⟩
    rw [hN, hD, hU]; push_cast; rw [div_one, lerr_self]; positivity

omit Θ in
/-- At a hand-off child the estimate is exact: `1 / c_FB′`, or `0`. -/
theorem handoff_est {n d : ℕ} {c : RegNode n} (V : HL.CVals) (hV : V.tc = 3)
    (hcc : V.c = ![(HL.fbNp (mN c) (ysN c d) : ℤ), (HL.fbDp (mN c) (ysN c d) : ℤ), 0, 0]) {U : ℝ}
    (hU : U = if (resDS d c).cFBp = 0 then 0 else 1 / ((resDS d c).cFBp : ℝ)) (j Γn Γd : ℕ) :
    (U = 0 ∧ HL.ucN Γn V ≤ 0) ∨ (0 < U ∧ 0 < HL.ucN Γn V ∧ 0 < HL.ucD Γd V ∧
      lerr ((HL.ucN Γn V : ℝ) / HL.ucD Γd V) U ≤ (1 / 2) ^ (j + 5)) := by
  have hcf := cFBp_mach c d
  set a := HL.fbNp (mN c) (ysN c d) with ha
  set b := HL.fbDp (mN c) (ysN c d) with hb
  unfold HL.ucN HL.ucD
  rw [hV, hcc]
  simp only [show ¬ (3 < 3) from by omega, if_true, if_false, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h0 : (a : ℤ) * b = 0
  · left
    simp only [h0, ↓reduceIte]; refine ⟨?_, le_rfl⟩
    rw [hU, if_pos]; rw [hcf]
    rcases mul_eq_zero.1 h0 with h | h
    · have : (a : ℚ) = 0 := by exact_mod_cast h
      rw [this, zero_div]
    · have : (b : ℚ) = 0 := by exact_mod_cast h
      rw [this, div_zero]
  · right
    simp only [h0, ↓reduceIte]
    have ha0 : 0 < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · exact absurd (by rw [h]; simp) h0
      · exact h
    have hb0 : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h | h
      · exact absurd (by rw [h]; simp) h0
      · exact h
    have hne : (resDS d c).cFBp ≠ 0 := by rw [hcf]; positivity
    rw [hU, if_neg hne, hcf]
    refine ⟨by positivity, by exact_mod_cast hb0, by exact_mod_cast ha0, ?_⟩
    have : ((b : ℤ) : ℝ) / ((a : ℤ) : ℝ) = 1 / (((a : ℚ) / b : ℚ) : ℝ) := by
      have : (0 : ℝ) < a := by exact_mod_cast ha0
      have : (0 : ℝ) < b := by exact_mod_cast hb0
      push_cast; field_simp
    rw [this, lerr_self]; positivity

/-- **The child's estimate** at a coin whose child is not FB-fallback: exact `0`, or positive within `2^{−(j+5)}`. -/
theorem child_est (hΘ : Θ.Supported) (hex : Θ.ExactAll) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {n d : ℕ} {v : RegNode n}
    {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S)
    (hnf : Θ.nodeType d (cChild Θ d v h S) ≠ .fbFallback) (j : ℕ) :
    (Θ.Ureal d (cChild Θ d v h S) = 0 ∧
        HL.ucN (qn Θ.Γ) (cvG0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j) ≤ 0) ∨
      (0 < Θ.Ureal d (cChild Θ d v h S) ∧
        0 < HL.ucN (qn Θ.Γ) (cvG0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j) ∧
        0 < HL.ucD (qd Θ.Γ) (cvG0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j) ∧
        lerr ((HL.ucN (qn Θ.Γ) (cvG0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j) : ℝ) /
          HL.ucD (qd Θ.Γ) (cvG0 Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j))
          (Θ.Ureal d (cChild Θ d v h S)) ≤ (1 / 2) ^ (j + 5)) := by
  set u := RegNode.exposed (Θ.rule d) v h with hu
  have hcv : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) (v.expose u S) := hc.child_vis Θ hex
  have hcons : (v.expose u S).Consistent d := Θ.visitable_consistent d hcv
  have hdn : d ≤ n := by have := hc.h2; omega
  have hnf' : Θ.nodeType d (v.expose u S) ≠ .fbFallback := hnf
  rw [show cChild Θ d v h S = v.expose u S from rfl]
  have htc : (cvG0 Θ c₀ c₁ p₀ d v u S j).tc = tyCode (Θ.nodeType d (v.expose u S)) := rfl
  have hNc : (cvG0 Θ c₀ c₁ p₀ d v u S j).Nc = ncV n d (v.expose u S) (tyCode (Θ.nodeType d (v.expose u S))) := rfl
  have hcc : (cvG0 Θ c₀ c₁ p₀ d v u S j).c = cvC Θ c₀ c₁ p₀ d v u S j := rfl
  cases ht : Θ.nodeType d (v.expose u S) with
  | base =>
    rw [ht] at htc hNc
    refine base_est hcons hdn (t := 0) (by norm_num) _ htc hNc ?_ (by simp only [Ureal, ht]) j _ _
    rw [hcc]; unfold cvC tcC; rw [ht]; rfl
  | baseFallback =>
    rw [ht] at htc hNc
    refine base_est hcons hdn (t := 1) (by norm_num) _ htc hNc ?_ (by simp only [Ureal, ht]) j _ _
    rw [hcc]; unfold cvC tcC; rw [ht]; rfl
  | fbFallback => exact absurd ht hnf'
  | handoff =>
    rw [ht] at htc
    refine handoff_est (d := d) (c := v.expose u S) _ htc ?_ (by simp only [Ureal, ht]) j _ _
    rw [hcc]; unfold cvC tcC; rw [ht]; rfl
  | outOfBand | tame =>
    rw [ht] at htc
    have hform' : (Θ.nodeType d (v.expose u S)).isFormula = true := by rw [ht]; rfl
    obtain ⟨hFn, hFd, hFerr⟩ := Θ.fp_node hΘ hc.h2 hc.hne hcv hform' hc₀ hK 0 (j + 5)
    have hFpc := Θ.Fp_node_pos hΘ hc.h2 hc.hne hcv hform'
    have hk := Θ.kNkD_pos hΘ (cI c₀ c₁ p₀ d v u S j).m
    have hIm : (cI c₀ c₁ p₀ d v u S j).m = (v.expose u S).m := mOf_enc (v.expose u S)
    have hKc : (Θ.Kfac (v.expose u S).m : ℝ) = (HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m : ℝ) /
        HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m := by
      rw [hIm]; exact Θ.Kfac_eq hΘ _
    have hΓ : (0 : ℝ) < Θ.Γ := by exact_mod_cast Θ.Γ_pos hΘ
    have hΓn := Θ.Γn_pos hΘ
    have hΓd : 0 < qd Θ.Γ := qd_pos _
    have hk1 : (0 : ℝ) < HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m := by exact_mod_cast hk.1
    have hk2 : (0 : ℝ) < HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m := by exact_mod_cast hk.2
    have hKv : (0 : ℝ) < Θ.Kfac (v.expose u S).m := by rw [hKc]; positivity
    have hUc : Θ.Ureal d (v.expose u S) = (Θ.Γ : ℝ) * Fp d (v.expose u S) * Θ.Kfac (v.expose u S).m := by
      rw [ExactDesign.Ureal_formula Θ hform']; exact max_eq_right (by positivity)
    have hc3 : 3 < (cvG0 Θ c₀ c₁ p₀ d v u S j).tc := by rw [htc]; decide
    have hcv' : cvC Θ c₀ c₁ p₀ d v u S j = ![((cI c₀ c₁ p₀ d v u S j).Fn : ℤ), ((cI c₀ c₁ p₀ d v u S j).Fd : ℤ),
        HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m,
        HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m] := by
      unfold cvC tcC; rw [ht]; rfl
    have hN : HL.ucN (qn Θ.Γ) (cvG0 Θ c₀ c₁ p₀ d v u S j) = (qn Θ.Γ : ℤ) * (cI c₀ c₁ p₀ d v u S j).Fn *
        HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m := by
      unfold HL.ucN; rw [if_pos hc3, hcc, hcv']; rfl
    have hD : HL.ucD (qd Θ.Γ) (cvG0 Θ c₀ c₁ p₀ d v u S j) = (qd Θ.Γ : ℤ) * (cI c₀ c₁ p₀ d v u S j).Fd *
        HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m := by
      unfold HL.ucD; rw [if_pos hc3, hcc, hcv']; rfl
    right
    refine ⟨by rw [hUc]; positivity, by rw [hN]; have := hk.1; positivity, by rw [hD]; have := hk.2; positivity, ?_⟩
    rw [hN, hD, hUc, hKc]
    have hFn' : (0 : ℝ) < (cI c₀ c₁ p₀ d v u S j).Fn := by exact_mod_cast hFn
    have hFd' : (0 : ℝ) < (cI c₀ c₁ p₀ d v u S j).Fd := by exact_mod_cast hFd
    have e : (((qn Θ.Γ : ℤ) * (cI c₀ c₁ p₀ d v u S j).Fn * HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m :
        ℤ) : ℝ) / (((qd Θ.Γ : ℤ) * (cI c₀ c₁ p₀ d v u S j).Fd *
          HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m : ℤ) : ℝ) =
        ((qn Θ.Γ : ℝ) / qd Θ.Γ) * (((cI c₀ c₁ p₀ d v u S j).Fn : ℝ) / (cI c₀ c₁ p₀ d v u S j).Fd) *
          ((HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m : ℝ) /
            HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ (cI c₀ c₁ p₀ d v u S j).m) := by
      have : (0 : ℝ) < qd Θ.Γ := by exact_mod_cast hΓd
      push_cast; field_simp
    rw [e, Θ.Γ_eq hΘ, lerr_scale (by positivity) hFpc hΓ (by positivity)]
    exact hFerr

/-- **The generic coin's result** approximates `2^j x_G` within `1`. -/
theorem coin_resG (hΘ : Θ.Supported) (hex : Θ.ExactAll) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {n d : ℕ} {v : RegNode n}
    {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S)
    (hnf : Θ.nodeType d (cChild Θ d v h S) ≠ .fbFallback) (j : ℕ) :
    |((cvG Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j).res : ℝ) - 2 ^ j * xG Θ d v h S| ≤ 1 := by
  set u := RegNode.exposed (Θ.rule d) v h with hu
  obtain ⟨ha, hb, hK4, hB, hUeq, hFp, hq, hUv, hB2, hFerr, hqerr, hLf⟩ :=
    Θ.coin_parent hΘ hex hc₀ hK hc j (cvC Θ c₀ c₁ p₀ d v u S j) 0
  have hS : S ∈ v.nbhds d u := hc.mem_nbhds Θ hex
  obtain ⟨-, hcond⟩ := Θ.formula_conds d v hc.hform (hex n d hc.h2 hc.hne v hc.hvis)
  obtain ⟨-, -, hx1, -⟩ := hcond hUv h
  have hx1' := hx1 S hS hnf
  have hKv : (0 : ℝ) < Θ.Kfac v.m := by
    have := hUv; rw [hUeq] at this
    have hΓ : (0 : ℝ) < Θ.Γ := by exact_mod_cast Θ.Γ_pos hΘ
    by_contra hneg; push_neg at hneg
    have : (Θ.Γ : ℝ) * Fp d v * Θ.Kfac v.m ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    linarith
  have hBt : (0 : ℝ) < (Θ.Btilde d v u : ℝ) := by
    have : (2 : ℝ) ≤ (Θ.Btilde d v u : ℝ) := by exact_mod_cast hB2
    linarith
  have hest := Θ.child_est hΘ hex hc₀ hK hc hnf j
  unfold xG
  rw [hUeq] at hx1' ⊢
  show |(HL.aJ j (HL.xGN (qn Θ.Γ) (qd Θ.Γ) (cvG0 Θ c₀ c₁ p₀ d v u S j))
      (HL.xGD (qn Θ.Γ) (qd Θ.Γ) (cvG0 Θ c₀ c₁ p₀ d v u S j)) : ℝ) - _| ≤ 1
  exact Θ.round_G hΘ ha hb hq hFp hK4 hB hKv hBt hx1' j _ _ hLf hFerr hqerr hest

/-! ### The FB-fallback coin's result -/

/-- **The FB-fallback coin's result** approximates `2^j x_F` within `1`. -/
theorem coin_resF (hΘ : Θ.Supported) (hex : Θ.ExactAll) {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) {n d : ℕ} {v : RegNode n}
    {h : v.residual.Nonempty} {S : Finset (Fin n)} (hc : CoinAt Θ n d v h S)
    (hfb : Θ.nodeType d (cChild Θ d v h S) = .fbFallback) (hgr : (resDS d (cChild Θ d v h S)).graphs.Nonempty)
    (j : ℕ) :
    |((cvF Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j).res : ℝ) - 2 ^ j * xF Θ d v h S| ≤ 1 := by
  obtain ⟨ha, hb, hK4, hB, hUeq, hFp, hq, hUv, hB2, hFerr, hqerr, hLf⟩ :=
    Θ.coin_parent hΘ hex hc₀ hK hc j (cvCF d v (RegNode.exposed (Θ.rule d) v h) S) 0
  obtain ⟨-, hcond⟩ := Θ.formula_conds d v hc.hform (hex n d hc.h2 hc.hne v hc.hvis)
  obtain ⟨-, -, -, hfbc⟩ := hcond hUv h
  set u := RegNode.exposed (Θ.rule d) v h with hu
  have hS : S ∈ v.nbhds d u := hc.mem_nbhds Θ hex
  have hcv : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) (v.expose u S) := hc.child_vis Θ hex
  have hcons : (v.expose u S).Consistent d := Θ.visitable_consistent d hcv
  have hgr' : (resDS d (v.expose u S)).graphs.Nonempty := hgr
  have hcard : 0 < ((v.expose u S).completions d).card := by
    rw [ExactDesign.card_completions_graphs hcons]; exact Finset.card_pos.2 hgr'
  obtain ⟨hcFB, hx1⟩ := hfbc S hS hfb hcard
  have hcf := cFB_mach (v.expose u S) d
  set a := HL.fbN (mN (v.expose u S)) (ysN (v.expose u S) d) with ha_def
  set b := HL.fbD (mN (v.expose u S)) (ysN (v.expose u S) d) with hb_def
  have hab : 0 < a ∧ 0 < b := by
    rw [hcf] at hcFB
    rcases div_pos_iff.1 hcFB with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · exact absurd h1 (not_lt.2 (Nat.cast_nonneg _))
  set V := cv0 Θ c₀ c₁ p₀ d v u S j (cvCF d v u S) 0 with hV
  have hc0 : V.c 0 = a := rfl
  have hc1 : V.c 1 = b := rfl
  have hc0p : 0 < V.c 0 := by rw [hc0]; exact_mod_cast hab.1
  have hc1p : 0 < V.c 1 := by rw [hc1]; exact_mod_cast hab.2
  have hΓn := Θ.Γn_pos hΘ
  have hΓd : 0 < qd Θ.Γ := qd_pos _
  have hΓ : (0 : ℝ) < Θ.Γ := by exact_mod_cast Θ.Γ_pos hΘ
  have hKv : (0 : ℝ) < Θ.Kfac v.m := by
    have := hUv; rw [hUeq] at this
    by_contra hneg; push_neg at hneg
    have : (Θ.Γ : ℝ) * Fp d v * Θ.Kfac v.m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
    linarith
  have hBt : (0 : ℝ) < (Θ.Btilde d v u : ℝ) := by
    have : (2 : ℝ) ≤ (Θ.Btilde d v u : ℝ) := by exact_mod_cast hB2
    linarith
  have hcFBr : (0 : ℝ) < ((resDS d (v.expose u S)).cFB : ℝ) := by exact_mod_cast hcFB
  have hden : (0 : ℝ) < ((resDS d (v.expose u S)).cFB : ℝ) * qp d v u S * Θ.Ureal d v * (Θ.Btilde d v u : ℝ) := by
    positivity
  have hxe : xF Θ d v h S = (1 / ((resDS d (v.expose u S)).cFB : ℝ)) /
      (qp d v u S * (((qn Θ.Γ : ℝ) / qd Θ.Γ) * Fp d v * Θ.Kfac v.m) * (Θ.Btilde d v u : ℝ)) := by
    unfold xF
    rw [Θ.Γ_eq hΘ, ← hUeq]
    show 1 / (((resDS d (v.expose u S)).cFB : ℝ) * qp d v u S * Θ.Ureal d v * (Θ.Btilde d v u : ℝ)) = _
    field_simp
  have hx0 : 0 < xF Θ d v h S := by unfold xF; exact div_pos one_pos hden
  have hx1' : xF Θ d v h S ≤ 1 := by unfold xF; exact (div_le_one hden).2 hx1
  show |(HL.aJ j (HL.xFN (qd Θ.Γ) V) (HL.xFD (qn Θ.Γ) V) : ℝ) - 2 ^ j * xF Θ d v h S| ≤ 1
  refine HL.aJ_approx hx0 hx1' (xFN_pos hΓd ha hb hc1p) (xFD_pos hΓn ha hb hc0p) j ?_
  rw [xF_ratio hΓn hΓd ha hb hc0p, hxe]
  have hUt : (0 : ℝ) < (V.c 1 : ℝ) / V.c 0 := by
    have : (0 : ℝ) < V.c 1 := by exact_mod_cast hc1p
    have : (0 : ℝ) < V.c 0 := by exact_mod_cast hc0p
    positivity
  have h := coin_lerr hΓn hΓd ha hb hUt (one_div_pos.2 hcFBr) hq hFp hK4 hB
  have hex0 : lerr ((V.c 1 : ℝ) / V.c 0) (1 / ((resDS d (v.expose u S)).cFB : ℝ)) = 0 := by
    have : ((V.c 1 : ℝ) / V.c 0) = 1 / ((resDS d (v.expose u S)).cFB : ℝ) := by
      rw [hc0, hc1, hcf]
      have : (0 : ℝ) < a := by exact_mod_cast hab.1
      have : (0 : ℝ) < b := by exact_mod_cast hab.2
      push_cast; field_simp
    rw [this, lerr_self]
  have hb' := lerr_budget j _ _ hLf
  rw [hex0] at h
  refine h.trans ((add_le_add (add_le_add le_rfl hqerr) hFerr).trans (le_trans ?_ hb'))
  have : (0 : ℝ) ≤ (1 / 2) ^ (j + 5) := by positivity
  linarith

end

end FullParams

end RegularSampling
