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


/-! ### The coins' fractions -/

section Frac

open HL

variable {V : CVals} {Γn Γd : ℕ}

theorem xGN_pos (hΓd : 0 < Γd) (ha : ∀ i, 0 < V.a i) (hb : ∀ i, 0 < V.b i) (hu : 0 < ucN Γn V) :
    0 < xGN Γn Γd V := by
  unfold xGN; have := ha 1; have := ha 3; have := ha 5; have := hb 1
  have : (0 : ℤ) < Γd := by exact_mod_cast hΓd
  positivity

theorem xGD_pos (hΓn : 0 < Γn) (ha : ∀ i, 0 < V.a i) (hb : ∀ i, 0 < V.b i) (hu : 0 < ucD Γd V) :
    0 < xGD Γn Γd V := by
  unfold xGD; have := ha 0; have := ha 2; have := ha 4; have := hb 0
  have : (0 : ℤ) < Γn := by exact_mod_cast hΓn
  positivity

theorem xGN_nonpos (hΓd : 0 < Γd) (ha : ∀ i, 0 < V.a i) (hb : ∀ i, 0 < V.b i) (hu : ucN Γn V ≤ 0) :
    xGN Γn Γd V ≤ 0 := by
  unfold xGN; have := ha 1; have := ha 3; have := ha 5; have := hb 1
  have : (0 : ℤ) < Γd := by exact_mod_cast hΓd
  have h : 0 ≤ V.a 3 * V.a 1 * V.a 5 * V.b 1 * Γd := by positivity
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hu h]

theorem xFN_pos (hΓd : 0 < Γd) (ha : ∀ i, 0 < V.a i) (hb : ∀ i, 0 < V.b i) (hc : 0 < V.c 1) :
    0 < xFN Γd V := by
  unfold xFN; have := ha 1; have := ha 3; have := ha 5; have := hb 1
  have : (0 : ℤ) < Γd := by exact_mod_cast hΓd
  positivity

theorem xFD_pos (hΓn : 0 < Γn) (ha : ∀ i, 0 < V.a i) (hb : ∀ i, 0 < V.b i) (hc : 0 < V.c 0) :
    0 < xFD Γn V := by
  unfold xFD; have := ha 0; have := ha 2; have := ha 4; have := hb 0
  have : (0 : ℤ) < Γn := by exact_mod_cast hΓn
  positivity

/-- The common denominator of both coins: `q̃ · (Γ F̃_v K_v) · B̃`. -/
def denR (Γn Γd : ℕ) (V : CVals) : ℝ :=
  ((V.a 2 : ℝ) / V.a 3) * (((Γn : ℝ) / Γd) * ((V.a 0 : ℝ) / V.a 1) * ((V.a 4 : ℝ) / V.a 5)) * ((V.b 0 : ℝ) / V.b 1)

theorem xG_ratio (hΓn : 0 < Γn) (hΓd : 0 < Γd) (ha : ∀ i, 0 < V.a i) (hb : ∀ i, 0 < V.b i)
    (hu : 0 < ucD Γd V) :
    ((xGN Γn Γd V : ℤ) : ℝ) / (xGD Γn Γd V : ℝ) = ((ucN Γn V : ℝ) / ucD Γd V) / denR Γn Γd V := by
  have h0 : (V.a 0 : ℝ) ≠ 0 := by exact_mod_cast (ha 0).ne'
  have h1 : (V.a 1 : ℝ) ≠ 0 := by exact_mod_cast (ha 1).ne'
  have h2 : (V.a 2 : ℝ) ≠ 0 := by exact_mod_cast (ha 2).ne'
  have h3 : (V.a 3 : ℝ) ≠ 0 := by exact_mod_cast (ha 3).ne'
  have h4 : (V.a 4 : ℝ) ≠ 0 := by exact_mod_cast (ha 4).ne'
  have h5 : (V.a 5 : ℝ) ≠ 0 := by exact_mod_cast (ha 5).ne'
  have b0 : (V.b 0 : ℝ) ≠ 0 := by exact_mod_cast (hb 0).ne'
  have b1 : (V.b 1 : ℝ) ≠ 0 := by exact_mod_cast (hb 1).ne'
  have hn : (Γn : ℝ) ≠ 0 := by exact_mod_cast hΓn.ne'
  have hd : (Γd : ℝ) ≠ 0 := by exact_mod_cast hΓd.ne'
  have hD : (ucD Γd V : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  unfold xGN xGD denR; push_cast
  field_simp

theorem xF_ratio (hΓn : 0 < Γn) (hΓd : 0 < Γd) (ha : ∀ i, 0 < V.a i) (hb : ∀ i, 0 < V.b i) (hc : 0 < V.c 0) :
    ((xFN Γd V : ℤ) : ℝ) / (xFD Γn V : ℝ) = ((V.c 1 : ℝ) / V.c 0) / denR Γn Γd V := by
  have h0 : (V.a 0 : ℝ) ≠ 0 := by exact_mod_cast (ha 0).ne'
  have h1 : (V.a 1 : ℝ) ≠ 0 := by exact_mod_cast (ha 1).ne'
  have h2 : (V.a 2 : ℝ) ≠ 0 := by exact_mod_cast (ha 2).ne'
  have h3 : (V.a 3 : ℝ) ≠ 0 := by exact_mod_cast (ha 3).ne'
  have h4 : (V.a 4 : ℝ) ≠ 0 := by exact_mod_cast (ha 4).ne'
  have h5 : (V.a 5 : ℝ) ≠ 0 := by exact_mod_cast (ha 5).ne'
  have b0 : (V.b 0 : ℝ) ≠ 0 := by exact_mod_cast (hb 0).ne'
  have b1 : (V.b 1 : ℝ) ≠ 0 := by exact_mod_cast (hb 1).ne'
  have hn : (Γn : ℝ) ≠ 0 := by exact_mod_cast hΓn.ne'
  have hd : (Γd : ℝ) ≠ 0 := by exact_mod_cast hΓd.ne'
  have hD : (V.c 0 : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold xFN xFD denR; push_cast
  field_simp

/-- **A coin's fraction against its bias**: `Ũ / (q̃ (Γ F̃_v K_v) B̃)` against `U / (q (Γ F_v K_v) B̃)`. -/
theorem coin_lerr (hΓn : 0 < Γn) (hΓd : 0 < Γd) (ha : ∀ i, 0 < V.a i) (hb : ∀ i, 0 < V.b i) {Ut U q Fv Kv Bt : ℝ}
    (hUt : 0 < Ut) (hU : 0 < U) (hq : 0 < q) (hFv : 0 < Fv) (hK : (V.a 4 : ℝ) / V.a 5 = Kv)
    (hB : (V.b 0 : ℝ) / V.b 1 = Bt) :
    lerr (Ut / denR Γn Γd V) (U / (q * (((Γn : ℝ) / Γd) * Fv * Kv) * Bt)) ≤
      lerr Ut U + lerr ((V.a 2 : ℝ) / V.a 3) q + lerr ((V.a 0 : ℝ) / V.a 1) Fv := by
  have p : ∀ i, (0 : ℝ) < V.a i := fun i => by exact_mod_cast ha i
  have pb : ∀ i, (0 : ℝ) < V.b i := fun i => by exact_mod_cast hb i
  have hg : (0 : ℝ) < (Γn : ℝ) / Γd := by
    have : (0 : ℝ) < Γn := by exact_mod_cast hΓn
    have : (0 : ℝ) < Γd := by exact_mod_cast hΓd
    positivity
  have hKv : 0 < Kv := by rw [← hK]; have := p 4; have := p 5; positivity
  have hBt : 0 < Bt := by rw [← hB]; have := pb 0; have := pb 1; positivity
  have h2 : (0 : ℝ) < (V.a 2 : ℝ) / V.a 3 := by have := p 2; have := p 3; positivity
  have h0 : (0 : ℝ) < (V.a 0 : ℝ) / V.a 1 := by have := p 0; have := p 1; positivity
  unfold denR; rw [hK, hB]
  exact lerr_coin hUt hU h2 hq h0 hFv hg hKv hBt

end Frac

end

end FullParams

end RegularSampling
