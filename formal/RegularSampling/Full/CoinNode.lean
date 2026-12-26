/-
  M5, formula nodes: the machine's coin values at a node.

  * `nodeI`: the `F_p` program's input at a node (`ℓ₀ = 64`, `r₀ = 62`); `fp_node`: at a formula node its fraction is
    positive and within log-error `2^{−p}` of `F_p` (`fpProg_lerr`, transported along `mOf = m`).
-/
import RegularSampling.Full.CoinBias
import RegularSampling.Full.FormLeaf
import RegularSampling.Machine.RM.FpBound
import RegularSampling.Full.QGlue

namespace RegularSampling

namespace FullParams

open RM RM.Comp BaseNode Finset Num

noncomputable section

variable (Θ : FullParams)

theorem ell0_eq : ell0 = 64 := by
  unfold ell0 IM.ell0
  have : ((1 + 3 : ℕ) : ℝ) / (1 / 8) = 32 := by norm_num
  rw [this]; norm_num

/-- Formula nodes have at least `7` residual vertices. -/
theorem formula_m7 (hΘ : Θ.Supported) {n d : ℕ} {v : RegNode n} (hform : (Θ.nodeType d v).isFormula = true) :
    7 ≤ v.m := by
  obtain ⟨hD, -, -, -, -, -, -, h64, -⟩ := hΘ
  obtain ⟨hm0, -⟩ := Rare.formula_facts Θ d hform
  have hm1 : Θ.m₁ < v.m := lt_of_le_of_lt (le_max_left _ _) hm0
  have hε : (0 : ℝ) < Θ.ε := by exact_mod_cast hD.ε_pos
  have hε8 : (Θ.ε : ℝ) ≤ 1 / 8 := by
    have h := hD.ε_le
    have : ((Θ.ε : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := by exact_mod_cast h
    simpa using this
  have h512 : (512 : ℝ) ≤ 64 / Θ.ε := by rw [le_div_iff₀ hε]; linarith
  have : (7 : ℝ) ≤ Θ.m₁ := by linarith
  have : 7 ≤ Θ.m₁ := by exact_mod_cast this
  omega

/-- **`F_p` along `m = m'`.** -/
theorem formulaF_cast {m m' : ℕ} (h : m = m') {y : Fin m → ℕ} {y' : Fin m' → ℕ} (hy : ∀ p, y p = y' (p.cast h))
    (ℓ r : ℕ) : (IM.formulaF (IM.completeHost m) y (IM.betaStar y) ℓ r).re =
      (IM.formulaF (IM.completeHost m') y' (IM.betaStar y') ℓ r).re := by
  subst h
  have : y = y' := funext fun p => by simpa using hy p
  subst this; rfl

/-- The `F_p` program's input at a node. -/
def nodeI (c₀ c₁ p₀ : ℕ) {n : ℕ} (d : ℕ) (w : RegNode n) (u p : ℕ) : HL.FpIn :=
  ⟨c₀, c₁, p₀, n, d, encE w.E, encA w.A, u, p, 64, 62⟩

/-- The fraction's parts are positive. -/
theorem fp_frac_pos {I : HL.FpIn} (hm : 7 ≤ I.m) {C : ℝ} (ht : IM.Tame C I.yF) (hC : C + 2 ≤ I.c₀)
    (hL : 2 * Kall C I.m I.ℓ₀ I.r₀ ≤ 2 ^ I.Lf) : 0 < I.Fn ∧ 0 < I.Fd := by
  have hbW := I.bW_pos
  have hw : ∀ j < I.m, 0 < I.w j := fun j hj => by rw [← I.fpAW_eq ⟨j, hj⟩]; exact fpAW_pos _ _ _ _ _
  have hVn : 0 < I.Vn := by
    have h := I.Vnum_pos hm ht hC hL
    have : (0 : ℤ) < I.Vn := by unfold HL.FpIn.Vn; rw [Int.toNat_of_nonneg h.le]; exact h
    exact_mod_cast this
  have hVd : 0 < I.Vd := by unfold HL.FpIn.Vd; have := HL.pdN_pos I.Pp; positivity
  have hMn : 0 < I.Mn := by
    unfold HL.FpIn.Mn HL.mnN
    refine Nat.mul_pos (prod_pos fun i _ => prod_pos fun k _ => ?_) (prod_pos fun j _ => by positivity)
    split_ifs <;> positivity
  have hEn : 0 < I.En := by
    unfold HL.FpIn.En HL.eEn; split_ifs
    · positivity
    · exact expFix_pos _ _ _ (HL.eNe_pos _ _ _)
  have hMd : 0 < I.Md := HL.mdN_pos (by omega) hw
  have hEd : 0 < I.Ed := HL.eEd_pos _ _ _
  have hS : 0 < Nat.sqrt (I.Vn * I.Vd * 4 ^ I.P0) := Nat.sqrt_pos.2 (by positivity)
  exact ⟨by unfold HL.FpIn.Fn; positivity, by unfold HL.FpIn.Fd; positivity⟩


/-- **`F_p` at a formula node**: the program's fraction is positive and within `2^{−p}`. -/
theorem fp_node (hΘ : Θ.Supported) {n d : ℕ} (h2 : 2 * d ≤ n - 1) (hne : (regAdj n d).Nonempty) {w : RegNode n}
    (hvis : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) w) (hform : (Θ.nodeType d w).isFormula = true)
    {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀)
    (hK : ∀ m, 7 ≤ m → 2 * Kall Θ.formC m 64 62 ≤ 2 ^ (c₁ + p₀ * Nat.size m)) (u p : ℕ) :
    0 < (nodeI c₀ c₁ p₀ d w u p).Fn ∧ 0 < (nodeI c₀ c₁ p₀ d w u p).Fd ∧
      lerr (((nodeI c₀ c₁ p₀ d w u p).Fn : ℝ) / (nodeI c₀ c₁ p₀ d w u p).Fd) (Fp d w) ≤ (1 / 2) ^ p := by
  obtain ⟨-, -, ht⟩ := formula_node_facts Θ hΘ h2 hne hvis hform
  have hm7 := Θ.formula_m7 hΘ hform
  set I := nodeI c₀ c₁ p₀ d w u p with hI
  have hIm : I.m = w.m := mOf_enc w
  have ht' : IM.Tame Θ.formC I.yF := tame_cast (mOf_enc w) (fun q => yOf_enc w d q) ht
  have hm7' : 7 ≤ I.m := hIm ▸ hm7
  have hL : 2 * Kall Θ.formC I.m I.ℓ₀ I.r₀ ≤ 2 ^ I.Lf := by
    refine (hK I.m hm7').trans (pow_le_pow_right₀ (by norm_num) ?_)
    have := HL.size_le_self I.m
    show c₁ + p₀ * Nat.size I.m ≤ p₀ * I.m + c₁ + I.m + 6
    have := Nat.mul_le_mul_left p₀ this
    omega
  obtain ⟨hFn, hFd⟩ := fp_frac_pos hm7' ht' hc₀ hL
  refine ⟨hFn, hFd, ?_⟩
  have h := HL.fpProg_lerr I hm7' ht' hc₀ (show Even 64 by decide) (show 3 ≤ 64 by decide) hL
  have e : Fp d w = (IM.formulaF (IM.completeHost I.m) I.yF (IM.betaStar I.yF) I.ℓ₀ I.r₀).re := by
    unfold Fp
    rw [ell0_eq]
    exact (formulaF_cast (mOf_enc w) (fun q => yOf_enc w d q) 64 62).symm
  rw [e]; exact h


/-- The exposed vertex's residual degree is at most `m`. -/
theorem resDeg_le_m {n d : ℕ} {v : RegNode n} {u : Fin n} {S : Finset (Fin n)} (hS : S ∈ v.nbhds d u) :
    v.resDeg d u ≤ v.m := by
  obtain ⟨hSc, hk⟩ := Finset.mem_powersetCard.1 hS
  rw [← hk]
  refine (card_le_card hSc).trans ((card_le_card (filter_subset _ _)).trans ((card_erase_le).trans ?_))
  rfl

/-- **`q(S)` at a formula node**: the program's fraction is positive and within `2k · 2 · 2^{−(p+L)}`. -/
theorem q_node (hΘ : Θ.Supported) {n d : ℕ} (h2 : 2 * d ≤ n - 1) (hne : (regAdj n d).Nonempty) {v : RegNode n}
    (hvis : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v) (hform : (Θ.nodeType d v).isFormula = true)
    {c₀ c₁ p₀ : ℕ} (hc₀ : Θ.formC + 2 ≤ c₀) {u : Fin n} {S : Finset (Fin n)} (hS : S ∈ v.nbhds d u) (p : ℕ) :
    0 < ((HL.qNv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) (nodeI c₀ c₁ p₀ d v u p).w (encE S) : ℝ) /
      HL.qDv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) (nodeI c₀ c₁ p₀ d v u p).w (encE S)) ∧
    lerr ((HL.qNv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) (nodeI c₀ c₁ p₀ d v u p).w
        (encE S) : ℝ) /
      HL.qDv (HL.clL n d (encE v.E) (encA v.A) u) (HL.resR (encE v.E) n) (nodeI c₀ c₁ p₀ d v u p).w (encE S))
      (qp d v u S) ≤ 2 * (v.resDeg d u) * (2 * (1 / 2) ^ (p + (nodeI c₀ c₁ p₀ d v u p).Lf)) := by
  obtain ⟨-, -, ht⟩ := formula_node_facts Θ hΘ h2 hne hvis hform
  have hm7 := Θ.formula_m7 hΘ hform
  set I := nodeI c₀ c₁ p₀ d v u p with hI
  have hIm : I.m = v.m := mOf_enc v
  have ht' : IM.Tame Θ.formC I.yF := tame_cast (mOf_enc v) (fun q => yOf_enc v d q) ht
  have hm3 : 3 ≤ I.m := by omega
  refine q_lerr v d hS I.w (fun q => ?_) (show 0 < I.bW from I.bW_pos) (fun q => ?_)
  · rw [← I.fpAW_eq q]; exact fpAW_pos _ _ _ _ _
  · rw [← I.fpAW_eq q, ← I.fpBW_eq]
    exact fp_weights hm3 ht' hc₀ I.Lf I.p q

end

end FullParams

end RegularSampling
