/-
  **The bias programs** (`coin_bias`): `sG`, `sF` approximate the coin biases in `P(n) (c (j + 1))^{DS}` steps on
  `P(n) (c (j + 1))^{DW}` bits, with `DS`, `DW` independent of the parameters.

  The offset is `κ(n, j) = K (n + 2)^E (j + 1)^{Dκ}`, computed by the expression `κLE` from the registers holding `n`
  and `j`; `Dκ = D₀ + 1 + dW` with `D₀` the uniform precision degree of the `F_p` inputs' quantities (`poly_mstF`)
  and `dW` that of the combination expressions.
-/
import RegularSampling.Full.CoinBound
import RegularSampling.Full.CoinApx
import RegularSampling.Full.ClsCost

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp Num Polynomial

noncomputable section

/-! ### The offset's expression -/

/-- `x^k` as an expression. -/
def lePow {a : ℕ} (x : RM.LE a) : ℕ → RM.LE a
  | 0 => .const 1
  | k + 1 => .bin .mul (lePow x k) x

theorem lePow_eval {a : ℕ} (x : RM.LE a) (σ : Fin a → ℕ) : ∀ k, (lePow x k).eval σ = x.eval σ ^ k
  | 0 => rfl
  | k + 1 => by
    show (lePow x k).eval σ * x.eval σ = _
    rw [lePow_eval x σ k, pow_succ]

/-- The offset `K (n + 2)^E (j + 1)^D` from the registers of `n` and `j`. -/
def κLE (X K E D : ℕ) : RM.LE (7 + abC X) :=
  .bin .mul (.bin .mul (.const K) (lePow (.bin .add (.var (pRC X 0)) (.const 2)) E))
    (lePow (.bin .add (.var (vA (abC X) 0)) (.const 1)) D)

theorem κLE_eval (X K E D : ℕ) (τ : Fin (7 + abC X) → ℕ) :
    (κLE X K E D).eval τ = K * (τ (pRC X 0) + 2) ^ E * (τ (vA (abC X) 0) + 1) ^ D := by
  show (K * (lePow _ E).eval τ) * (lePow _ D).eval τ = _
  rw [lePow_eval, lePow_eval]
  rfl

/-! ### The resources -/

/-- The steps' bound. -/
def stB (Θ : FullParams) (Sp : Polynomial ℕ) (w Kxs Kκ Eκ Dκ K₀ E₀ D₀ n j c : ℕ) : ℕ :=
  (2 * Sp.eval n + chS n + 6 * w + 400 + 100000 * ((n + 1) * c) ^ 6) +
    ((Kxs + 12 * (Kκ * (n + 2) ^ Eκ * (j + 1) ^ Dκ) + (Θ.SGn n + 2 * Mb K₀ E₀ D₀ n j + Θ.SGj n j) +
      9 * (160 + 24 + 5) + 40) + (3 * 5 + 1))

/-- The width's bound. -/
def wdB (Bp : Polynomial ℕ) (Kκ Eκ Dκ n j c : ℕ) : ℕ :=
  ((j + 1) + (n * n + 3) + Bp.eval n + ((n * n + 1 + 2) * (n + 1) + 1) + ((n + 2 + 2) * (1 + 1) + 1) +
    (n + 9) ^ 4 * c) + ((Kκ * (n + 2) ^ Eκ * (j + 1) ^ Dκ + 2) * (Lst n + 1) + 1)

theorem RB_κ (Kκ Eκ Dκ : ℕ) : RB Dκ (fun n j _ => Kκ * (n + 2) ^ Eκ * (j + 1) ^ Dκ) := by
  have h : PolyBdN (fun n => (n + 2) ^ Eκ) := by polybd
  exact ((((RB.const Kκ).mul (RB.ofN h)).mul (RB.j1.pow Dκ)).mono (by omega)).le fun _ _ _ _ => le_rfl

theorem RB_stB (Θ : FullParams) (Sp : Polynomial ℕ) (w Kxs Kκ Eκ Dκ K₀ E₀ D₀ : ℕ) :
    RB (6 + Dκ + D₀ + dK) (fun n j c => stB Θ Sp w Kxs Kκ Eκ Dκ K₀ E₀ D₀ n j c) := by
  have hSp : PolyBdN (fun n => Sp.eval n) := PolyBdN.poly Sp PolyBdN.id
  have hch : PolyBdN chS := by
    show PolyBdN (fun n => chS n)
    unfold chS HL.xS HL.xPreS; polybd
  have ha : PolyBdN (fun n => 2 * Sp.eval n + chS n + 6 * w + 400) := by polybd
  have hn1 : PolyBdN (fun n => n + 1) := by polybd
  have t1 : RB (6 + Dκ + D₀ + dK) (fun n j c => 2 * Sp.eval n + chS n + 6 * w + 400) := (RB.ofN ha).mono (by omega)
  have t2 : RB (6 + Dκ + D₀ + dK) (fun n j c => 100000 * ((n + 1) * c) ^ 6) :=
    ((RB.const 100000).mul (((RB.ofN hn1).mul RB.c1).pow 6)).mono (by omega)
  have t3 : RB (6 + Dκ + D₀ + dK) (fun n j c => Kxs) := (RB.const Kxs).mono (by omega)
  have t4 : RB (6 + Dκ + D₀ + dK) (fun n j c => 12 * (Kκ * (n + 2) ^ Eκ * (j + 1) ^ Dκ)) :=
    ((RB.const 12).mul (RB_κ Kκ Eκ Dκ)).mono (by omega)
  have t5 : RB (6 + Dκ + D₀ + dK) (fun n j c => Θ.SGn n) := (RB.ofN Θ.pbn_SGn).mono (by omega)
  have t6 : RB (6 + Dκ + D₀ + dK) (fun n j c => 2 * Mb K₀ E₀ D₀ n j) := ((RB.const 2).mul (RB_Mb K₀ E₀ D₀)).mono (by omega)
  have t7 : RB (6 + Dκ + D₀ + dK) (fun n j c => Θ.SGj n j) := Θ.RB_SGj.mono (by omega)
  have t8 : RB (6 + Dκ + D₀ + dK) (fun n j c => 9 * (160 + 24 + 5) + 40 + (3 * 5 + 1)) := (RB.const _).mono (by omega)
  refine (((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add t8).le fun n j c _ => ?_
  unfold stB; omega

theorem RB_wdB (Bp : Polynomial ℕ) (Kκ Eκ Dκ : ℕ) : RB (Dκ + 1) (fun n j c => wdB Bp Kκ Eκ Dκ n j c) := by
  have hBp : PolyBdN (fun n => Bp.eval n) := PolyBdN.poly Bp PolyBdN.id
  have hn : PolyBdN (fun n => (n * n + 3) + Bp.eval n + ((n * n + 1 + 2) * (n + 1) + 1) +
      ((n + 2 + 2) * (1 + 1) + 1)) := by polybd
  have hn9 : PolyBdN (fun n => (n + 9) ^ 4) := by polybd
  have hL : PolyBdN (fun n => Lst n + 1) := pbn_Lst.add (PolyBdN.const 1)
  have t1 : RB (Dκ + 1) (fun n j c => j + 1) := RB.j1.mono (by omega)
  have t2 : RB (Dκ + 1) (fun n j c => (n * n + 3) + Bp.eval n + ((n * n + 1 + 2) * (n + 1) + 1) +
      ((n + 2 + 2) * (1 + 1) + 1)) := (RB.ofN hn).mono (by omega)
  have t3 : RB (Dκ + 1) (fun n j c => (n + 9) ^ 4 * c) := ((RB.ofN hn9).mul RB.c1).mono (by omega)
  have t4 : RB (Dκ + 1) (fun n j c => (Kκ * (n + 2) ^ Eκ * (j + 1) ^ Dκ + 2) * (Lst n + 1)) :=
    (((RB_κ Kκ Eκ Dκ).add ((RB.const 2).mono (by omega))).mul (RB.ofN hL)).mono (by omega)
  have t5 : RB (Dκ + 1) (fun n j c => 1) := (RB.const 1).mono (by omega)
  refine ((((t1.add t2).add t3).add t4).add t5).le fun n j c _ => ?_
  unfold wdB; omega

/-! ### The bias programs -/

theorem update_le_one {k : ℕ} (z' : Fin k → ℕ) (i : Fin k) (t : ℕ) (h1 : ∀ j, z' j ≤ 1) (ht : t ≤ 1) :
    ∀ j, Function.update z' i t j ≤ 1 := fun j => by
  rw [Function.update_apply]; split_ifs
  · exact ht
  · exact h1 j

theorem coin_bias_proof : ∃ cE : ℕ, coinE ≤ cE ∧ ∀ Θ : FullParams, Θ.Supported → Θ.ExactAll →
    ∃ X₀, ∀ X ≥ X₀, ∀ hX : 2 ≤ X, ∃ (sG sF : LS (7 + abC X)) (DS DW : ℕ), 1 ≤ DW ∧ 2 * (DS + DW * 53) ≤ cE ∧
      BiasSpec Θ X hX sG sF DS DW := by
  obtain ⟨D₀, hD₀⟩ := poly_mstF
  refine ⟨max coinE (2 * ((6 + (D₀ + 1 + dW) + D₀ + dK) + ((D₀ + 1 + dW) + 1) * 53)), le_max_left _ _,
    fun Θ hΘ hex => ?_⟩
  -- the constants of the `F_p` inputs
  obtain ⟨c₁, p₀, hK⟩ := Num.Kall_bd Θ.formC 64 62
  set c₀ := ⌈Θ.formC⌉₊ + 2 with hc₀def
  have hc₀ : Θ.formC + 2 ≤ c₀ := by
    rw [hc₀def]; push_cast; linarith [Nat.le_ceil Θ.formC]
  obtain ⟨K₀, E₀, hM⟩ := hD₀ c₀ c₁ p₀ Θ.formC
  -- the classification
  obtain ⟨w, hcls⟩ := Θ.cls_leaf_proof hΘ
  obtain ⟨cls, Sp, Bp, hcl⟩ := hcls w le_rfl
  -- the offset
  obtain ⟨Kκ, Eκ, hκ⟩ := (Θ.RB_Gκ K₀ E₀ D₀).at_one
  set Dκ := D₀ + 1 + dW with hDκ
  set κf : ℕ → ℕ → ℕ := fun n j => Kκ * (n + 2) ^ Eκ * (j + 1) ^ Dκ with hκf
  have hGκ : ∀ n j, Θ.Gκ K₀ E₀ D₀ n j < κf n j := fun n j => by
    have := hκ n j; simp only [hκf]; omega
  refine ⟨310 + w, fun X hX hX2 => ?_⟩
  have hw : 310 + w ≤ X := hX
  set Kx := κLE X Kκ Eκ Dκ with hKx
  have hKxe : ∀ τ : Fin (7 + abC X) → ℕ, Kx.eval τ = κf (τ (pRC X 0)) (τ (vA (abC X) 0)) := fun τ => by
    rw [hKx, κLE_eval]
  refine ⟨coinL X w hw cls Kx (coinPG Θ c₀ c₁ p₀), coinL X w hw cls Kx (coinPF Θ c₀ c₁ p₀),
    6 + Dκ + D₀ + dK, Dκ + 1, by omega, le_max_right _ _, ?_⟩
  -- the polynomial
  obtain ⟨KS, ES, hS⟩ := RB_stB Θ Sp w Kx.steps Kκ Eκ Dκ K₀ E₀ D₀
  obtain ⟨KW, EW, hW⟩ := RB_wdB Bp Kκ Eκ Dκ
  refine ⟨C (KS + KW) * (Polynomial.X + C 2) ^ (ES + EW), ?_⟩
  have hP : ∀ n, (C (KS + KW) * (Polynomial.X + C 2) ^ (ES + EW) : Polynomial ℕ).eval n =
      (KS + KW) * (n + 2) ^ (ES + EW) := fun n => by simp
  have hPS : ∀ n j c, 1 ≤ c → stB Θ Sp w Kx.steps Kκ Eκ Dκ K₀ E₀ D₀ n j c ≤
      (KS + KW) * (n + 2) ^ (ES + EW) * (c * (j + 1)) ^ (6 + Dκ + D₀ + dK) := fun n j c hc => by
    refine (hS n j c hc).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (by omega))))
  have hPW : ∀ n j c, 1 ≤ c → wdB Bp Kκ Eκ Dκ n j c ≤
      (KS + KW) * (n + 2) ^ (ES + EW) * (c * (j + 1)) ^ (Dκ + 1) := fun n j c hc => by
    refine (hW n j c hc).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (by omega))))
  intro n d v h S hc z hz
  have hdn : d ≤ n := by have := hc.h2; omega
  have hσ : ∀ z' : Fin (2 + X) → ℕ, (∀ i, z' i ≤ 1) →
      msz (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z') ≤ n * n + 3 :=
    fun z' hz' => (msz_right_le (cr 0 0 0 0 0 0 0) _).trans
      (msz_cdat_le d v _ S hdn _ z' (fun i => by fin_cases i <;> simp [cr]) hz')
  have hz1 := hz.2.2
  have hzS : ∀ (t₁ t₂ : ℕ) (x : Fin X), 2 ≤ x.val →
      Function.update (Function.update z (cTR X hX2) t₁) (cSR X hX2) t₂ (zS X x) = 0 := fun t₁ t₂ x hx => by
    have h1 : zS X x ≠ cSR X hX2 := fun e => by
      have := congrArg Fin.val e; simp [zS, cSR] at this; omega
    have h2 : zS X x ≠ cTR X hX2 := fun e => by
      have := congrArg Fin.val e; simp [zS, cTR] at this; omega
    rw [Function.update_of_ne h1, Function.update_of_ne h2]; exact hz.2.1 x
  constructor
  · -- the generic coin
    intro hnf
    set z' := Function.update z (cTR X hX2) 0 with hz'
    have hz'S : ∀ x : Fin X, 2 ≤ x.val → z' (zS X x) = 0 := fun x hx => by
      have := hzS 0 0 x hx
      have h1 : zS X x ≠ cTR X hX2 := fun e => by
        have := congrArg Fin.val e; simp [zS, cTR] at this; omega
      rw [hz', Function.update_of_ne h1]; exact hz.2.1 x
    have hm := hσ z' (update_le_one z _ 0 hz1 (by omega))
    refine ⟨fun j => (cvG Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j).res,
      fun j => Θ.coin_resG hΘ hex hc₀ hK hc hnf j, fun j => HL.aJ_size j _ _, fun j u' hu' => ?_⟩
    have hcs := coinSize_pos Θ d (cChild Θ d v h S)
    have hκe : κf n j = Kκ * (n + 2) ^ Eκ * (j + 1) ^ Dκ := rfl
    set W := (j + 1) + (n * n + 3) + Bp.eval n + ((n * n + 1 + 2) * (n + 1) + 1) + ((n + 2 + 2) * (1 + 1) + 1) +
      (n + 9) ^ 4 * Θ.coinSize d (cChild Θ d v h S) with hWdef
    have r := runG X w hw Θ c₀ c₁ p₀ hΘ hex hc₀ hK cls Sp Bp hcl Kx κf hKxe hc z' hz'S j u' hu' (W := W)
      (max_le (by omega) (by omega)) (by omega) (by omega) (by omega)
      (fun h2 => (Θ.VB_le d _ h2).trans (by omega))
      (Θ.reqG_of hΘ hex hc₀ hK hM hc j (hGκ n j))
    refine r.mono ?_ ?_
    · have h1 := Θ.preSteps_le w Sp d v (RegNode.exposed (Θ.rule d) v h) S
      have h2 := Θ.stG_le hΘ hex hc₀ hK hM hc j
      refine le_trans ?_ ((hPS n j _ hcs).trans_eq (by rw [hP]))
      unfold stB
      show _ ≤ (2 * Sp.eval n + chS n + 6 * w + 400 + 100000 * ((n + 1) * Θ.coinSize d (cChild Θ d v h S)) ^ 6) + _
      have : preSteps w Θ Sp d v (RegNode.exposed (Θ.rule d) v h) S ≤ 2 * Sp.eval n + chS n + 6 * w + 400 +
          100000 * ((n + 1) * Θ.coinSize d (cChild Θ d v h S)) ^ 6 := h1
      omega
    · refine le_trans ?_ ((hPW n j _ hcs).trans_eq (by rw [hP]))
      unfold wdB
      rw [size_VB_pow, hκe]
      exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  · -- the FB coin
    intro hfb hgr
    set z' := Function.update (Function.update z (cTR X hX2) 1) (cSR X hX2) 0 with hz'
    have hm := hσ z' (update_le_one _ _ 0 (update_le_one z _ 1 hz1 le_rfl) (by omega))
    refine ⟨fun j => (cvF Θ c₀ c₁ p₀ d v (RegNode.exposed (Θ.rule d) v h) S j).res,
      fun j => Θ.coin_resF hΘ hex hc₀ hK hc hfb hgr j, fun j => HL.aJ_size j _ _, fun j u' hu' => ?_⟩
    have hcs : 1 ≤ formulaWork v := Nat.one_le_pow _ _ (by omega)
    have hnb : ¬ tyCode (Θ.nodeType d (cChild Θ d v h S)) < 2 := by rw [hfb]; decide
    have hκe : κf n j = Kκ * (n + 2) ^ Eκ * (j + 1) ^ Dκ := rfl
    set W := (j + 1) + (n * n + 3) + Bp.eval n + ((n * n + 1 + 2) * (n + 1) + 1) + ((n + 2 + 2) * (1 + 1) + 1) +
      (n + 9) ^ 4 * formulaWork v with hWdef
    have r := runF X w hw Θ c₀ c₁ p₀ hΘ hc₀ hK cls Sp Bp hcl Kx κf hKxe hc z' (hzS 1 0) j u' hu' (W := W)
      (max_le (by omega) (by omega)) (by omega) (by omega) (by omega) (fun h2 => absurd h2 hnb)
      (Θ.reqF_of hΘ hex hc₀ hK hM hc j (hGκ n j))
    refine r.mono ?_ ?_
    · have h1 := Θ.preSteps_le w Sp d v (RegNode.exposed (Θ.rule d) v h) S
      have h2 := Θ.stF_le hΘ hc₀ hK hM hc j
      have hcnt : preSteps w Θ Sp d v (RegNode.exposed (Θ.rule d) v h) S ≤
          2 * Sp.eval n + chS n + 6 * w + 400 + 100000 * ((n + 1) * formulaWork v) ^ 6 := by
        refine le_trans ?_ (Nat.le_add_right _ _)
        unfold preSteps cntS
        rw [if_neg (show ¬ tyCode (Θ.nodeType d (v.expose (RegNode.exposed (Θ.rule d) v h) S)) < 2 from hnb)]
        omega
      refine le_trans ?_ ((hPS n j _ hcs).trans_eq (by rw [hP]))
      unfold stB
      omega
    · refine le_trans ?_ ((hPW n j _ hcs).trans_eq (by rw [hP]))
      unfold wdB
      rw [size_VB_pow, hκe]
      exact max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)

end

end FullParams

end RegularSampling
