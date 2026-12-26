/-
  M5, formula nodes: the coin machine's approximation programs (`ApxSpec`) from deterministic bias programs.

  A bias program is a LOOP program `s` on the coin's registers which, from the coin's state with the precision `j`
  in coin register `0`, writes an integer `A j` with `|A j − 2^j x| ≤ 1` into the coin registers `4, 5`
  (`ApxRun`), in `P(n) (c (j + 1))^{DS}` steps on registers of `P(n) (c (j + 1))^{DW}` bits, `c` the coin's declared
  size (exponential in `m` at BASE-type children, whose bias needs the exact count). With `2 (DS + 53 DW) ≤ 400` the
  machine cost is within a polynomial in `n` times `(b + 1)^53` times the declared work `c (c + j + 1)^e`
  (`apxSpec_of_bias`).
-/
import RegularSampling.Full.CoinPart
import RegularSampling.Machine.RM.HLApx

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-- **A bias program's runs** at the data `σ`: the approximations `A j` of `2^j x`, in polynomial resources. -/
def ApxRun {X : ℕ} (s : LS (7 + abC X)) (σ : Fin (abC X) → ℕ) (x : ℝ) (c n DS DW : ℕ) (P : Polynomial ℕ) : Prop :=
  ∃ A : ℕ → ℤ, (∀ j, |(A j : ℝ) - 2 ^ j * x| ≤ 1) ∧ (∀ j, Nat.size (A j).natAbs ≤ j + 1) ∧
    ∀ j u, u < 2 ^ j →
      LS.Run s (apE σ (j, u)) (apA σ A j u) (P.eval n * (c * (j + 1)) ^ DS) (P.eval n * (c * (j + 1)) ^ DW)

/-- **The two bias programs.** -/
def BiasSpec (Θ : FullParams) (X : ℕ) (hX : 2 ≤ X) (sG sF : LS (7 + abC X)) (DS DW : ℕ) : Prop :=
  ∃ P : Polynomial ℕ, ∀ n d (v : RegNode n) (h : v.residual.Nonempty) S, CoinAt Θ n d v h S → ∀ z, ZOk X z →
    (Θ.nodeType d (cChild Θ d v h S) ≠ .fbFallback →
      ApxRun sG (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
        (Function.update z (cTR X hX) 0)) (xG Θ d v h S) (Θ.coinSize d (cChild Θ d v h S)) n DS DW P) ∧
    (Θ.nodeType d (cChild Θ d v h S) = .fbFallback → (resDS d (cChild Θ d v h S)).graphs.Nonempty →
      ApxRun sF (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S)
        (Function.update (Function.update z (cTR X hX) 1) (cSR X hX) 0)) (xF Θ d v h S) (formulaWork v) n DS DW
        P)

/-! ### The cost of a bias program -/

theorem opc_maxb' (k b Y : ℕ) : opc k (max b Y) ≤ opc k 0 * (Y + 1) ^ 53 * (b + 1) ^ 53 := opc_maxb k b Y

/-- The cost constant: `P · ((nn + 1)(C + 2)(P + n² + 5))^53 · opc k 0`. -/
def biasK (k C nn : ℕ) (P : Polynomial ℕ) : Polynomial ℕ :=
  P * (Polynomial.C ((nn + 1) * (C + 2)) * (P + Polynomial.X * Polynomial.X + Polynomial.C 5)) ^ 53 *
    Polynomial.C (opc k 0)

theorem biasK_eval (k C nn n : ℕ) (P : Polynomial ℕ) :
    (biasK k C nn P).eval n = P.eval n * ((nn + 1) * (C + 2) * (P.eval n + n * n + 5)) ^ 53 * opc k 0 := by
  simp only [biasK, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X]

theorem bias_arg (nn C Q T : ℕ) (hT : 1 ≤ T) :
    max 1 (nn * (Q * T + C + 1) + Q * T) + 1 ≤ (nn + 1) * (C + 2) * (Q + 1) * T := by
  have e : (C + 2) * (Q + 1) * T = (C + 2) * (Q * T) + (C + 2) * T := by ring
  have h1 : Q * T ≤ (C + 2) * (Q * T) := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : C + 2 ≤ (C + 2) * T := Nat.le_mul_of_pos_right _ hT
  have hX1 : Q * T + C + 1 ≤ (C + 2) * (Q + 1) * T := by rw [e]; omega
  have hX2 : Q * T + 2 ≤ (C + 2) * (Q + 1) * T := by rw [e]; omega
  have hm : max 1 (nn * (Q * T + C + 1) + Q * T) ≤ nn * (Q * T + C + 1) + Q * T + 1 := by
    rcases le_total 1 (nn * (Q * T + C + 1) + Q * T) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have h3 : nn * (Q * T + C + 1) ≤ nn * ((C + 2) * (Q + 1) * T) := Nat.mul_le_mul_left _ hX1
  calc max 1 (nn * (Q * T + C + 1) + Q * T) + 1 ≤ nn * ((C + 2) * (Q + 1) * T) + (C + 2) * (Q + 1) * T := by
        omega
    _ = (nn + 1) * (C + 2) * (Q + 1) * T := by ring

theorem bias_cost (k b C nn DS DW c e n j : ℕ) (P : Polynomial ℕ) (hc : 1 ≤ c) (hD : 2 * (DS + DW * 53) ≤ e) :
    detK k b (P.eval n * (c * (j + 1)) ^ DS) ((P.eval n + n * n + 4) * (c * (j + 1)) ^ DW) C nn ≤
      (biasK k C nn P).eval n * (b + 1) ^ 53 * (c * (c + j + 1) ^ e) := by
  rw [biasK_eval]
  have hT : 1 ≤ (c * (j + 1)) ^ DW := Nat.one_le_pow _ _ (Nat.mul_pos (by omega) (by omega))
  have hje : (c * (j + 1)) ^ DS * ((c * (j + 1)) ^ DW) ^ 53 ≤ c * (c + j + 1) ^ e := by
    rw [← pow_mul, ← pow_add]
    have hcj : c * (j + 1) ≤ (c + j + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    calc (c * (j + 1)) ^ (DS + DW * 53) ≤ ((c + j + 1) ^ 2) ^ (DS + DW * 53) := Nat.pow_le_pow_left hcj _
      _ = (c + j + 1) ^ (2 * (DS + DW * 53)) := by rw [← pow_mul]
      _ ≤ (c + j + 1) ^ e := Nat.pow_le_pow_right (by omega) hD
      _ ≤ c * (c + j + 1) ^ e := Nat.le_mul_of_pos_left _ (by omega)
  generalize (c * (j + 1)) ^ DW = T at hT hje ⊢
  generalize (c * (j + 1)) ^ DS = U at hje ⊢
  generalize P.eval n = p at ⊢
  have hY := bias_arg nn C (p + n * n + 4) T hT
  have hop := opc_maxb' k b (max 1 (nn * ((p + n * n + 4) * T + C + 1) + (p + n * n + 4) * T))
  have hpow : (max 1 (nn * ((p + n * n + 4) * T + C + 1) + (p + n * n + 4) * T) + 1) ^ 53 ≤
      ((nn + 1) * (C + 2) * (p + n * n + 5)) ^ 53 * T ^ 53 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by rw [show p + n * n + 5 = p + n * n + 4 + 1 by omega]; exact hY) _
  unfold detK
  generalize ((nn + 1) * (C + 2) * (p + n * n + 5)) = B at hpow ⊢
  generalize opc k (max b (max 1 (nn * ((p + n * n + 4) * T + C + 1) + (p + n * n + 4) * T))) = O at hop ⊢
  generalize (max 1 (nn * ((p + n * n + 4) * T + C + 1) + (p + n * n + 4) * T) + 1) ^ 53 = Y at hop hpow
  calc p * U * O ≤ p * U * (opc k 0 * (B ^ 53 * T ^ 53) * (b + 1) ^ 53) :=
        Nat.mul_le_mul_left _ (hop.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow)))
    _ = p * B ^ 53 * opc k 0 * (b + 1) ^ 53 * (U * T ^ 53) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hje

/-- From a bias program's runs to the approximation program's implementation. -/
theorem apxFor_of_run {X : ℕ} (s : LS (7 + abC X)) (σ : Fin (abC X) → ℕ) (x : ℝ) (c n DS DW : ℕ)
    (P : Polynomial ℕ) (hσ : msz σ ≤ n * n + 3) (h : ApxRun s σ x c n DS DW P) (hc : 1 ≤ c) (k b e : ℕ)
    (hDW : 1 ≤ DW) (hD : 2 * (DS + DW * 53) ≤ e) (C nn : ℕ) (hC : s.mc ≤ C) (hnn : s.nnm ≤ nn) :
    ApxFor (.det s) σ x c k b (((biasK k C nn P).eval n : ℕ) * (((b + 1) ^ 53 : ℕ) : ℝ≥0∞)) e := by
  obtain ⟨A, hA, hsz, hrun⟩ := h
  refine ⟨A, hA, fun j => (hsz j).trans (by omega), fun j u hu => ?_⟩
  have hT : j + 1 ≤ (c * (j + 1)) ^ DW :=
    (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_self_pow (by omega) _)
  have hT1 : 1 ≤ (c * (j + 1)) ^ DW := by omega
  have hW : P.eval n * (c * (j + 1)) ^ DW ≤ (P.eval n + n * n + 4) * (c * (j + 1)) ^ DW :=
    Nat.mul_le_mul_right _ (by omega)
  have hr := (hrun j u hu).mono le_rfl hW
  have hm : msz (apE σ (j, u)) ≤ (P.eval n + n * n + 4) * (c * (j + 1)) ^ DW := by
    refine (HL.msz_apE σ hu).trans (max_le ?_ ?_)
    · exact hT.trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact hσ.trans (le_trans (by omega) (Nat.le_mul_of_pos_right _ hT1))
  refine HL.Impl.det_work hr C hC hm k b c (c + j) ?_
  have hk := bias_cost k b C nn DS DW c e n j P hc hD
  have hk' := HL.detK_mono (k := k) (b₀ := b) (S := P.eval n * (c * (j + 1)) ^ DS)
    (W := (P.eval n + n * n + 4) * (c * (j + 1)) ^ DW) (C := C) (C' := C) le_rfl le_rfl le_rfl hnn
  calc (detK k b (P.eval n * (c * (j + 1)) ^ DS) ((P.eval n + n * n + 4) * (c * (j + 1)) ^ DW) C s.nnm : ℝ≥0∞)
      ≤ ((biasK k C nn P).eval n * (b + 1) ^ 53 * (c * (c + j + 1) ^ e) : ℕ) := by
        exact_mod_cast hk'.trans hk
    _ = (((biasK k C nn P).eval n : ℕ) : ℝ≥0∞) * (((b + 1) ^ 53 : ℕ) : ℝ≥0∞) * ((c * (c + j + 1) ^ e : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_mul, Nat.cast_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left le_self_add zero_le

/-- **The approximation programs from the bias programs.** -/
theorem apxSpec_of_bias (Θ : FullParams) {X : ℕ} (hX : 2 ≤ X) (sG sF : LS (7 + abC X)) (DS DW : ℕ)
    (hB : BiasSpec Θ X hX sG sF DS DW) (hDW : 1 ≤ DW) {cE : ℕ} (hD : 2 * (DS + DW * 53) ≤ cE) :
    ApxSpec Θ X hX (.det sG) (.det sF) cE coinC := by
  obtain ⟨P, hP⟩ := hB
  intro k e' he'
  refine ⟨biasK k (sG.mc + sF.mc) (sG.nnm + sF.nnm) P, 53, by decide, ?_⟩
  intro n d v h S hc z hz b
  have hd : d ≤ n := by have := hc.h2; omega
  obtain ⟨hG, hF⟩ := hP n d v h S hc z hz
  have hσ : ∀ z' : Fin (2 + X) → ℕ, (∀ i, z' i ≤ 1) →
      msz (cdat X n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) (encE S) z') ≤ n * n + 3 :=
    fun z' hz' => (msz_right_le (cr 0 0 0 0 0 0 0) _).trans
      (msz_cdat_le d v _ S hd _ z' (fun i => by fin_cases i <;> simp [cr]) hz')
  have hupd : ∀ (z' : Fin (2 + X) → ℕ) (i : Fin (2 + X)) (t : ℕ), (∀ j, z' j ≤ 1) → t ≤ 1 →
      ∀ j, Function.update z' i t j ≤ 1 := fun z' i t h1 ht j => by
    rw [Function.update_apply]; split_ifs
    · exact ht
    · exact h1 j
  have hz1 := hz.2.2
  refine ⟨fun hnf => apxFor_of_run sG _ _ _ n DS DW P (hσ _ (hupd z _ 0 hz1 (by omega))) (hG hnf)
      (coinSize_pos Θ d _) k b e' hDW (hD.trans he') _ _ (by omega) (by omega),
    fun hfb hgr => apxFor_of_run sF _ _ _ n DS DW P
      (hσ _ (hupd _ _ 0 (hupd z _ 1 hz1 le_rfl) (by omega))) (hF hfb hgr)
      (Nat.one_le_pow _ _ (by omega)) k b e' hDW (hD.trans he') _ _ (by omega) (by omega)⟩

end

end FullParams

end RegularSampling
