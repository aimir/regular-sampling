/-
  Certified numerics on the machine: the exponential of the `F_p` exponent (layout `HS 96 24`).

  From the exponent's numerator `NE` (`48`), its denominator `DE > 0` (`49`) and `P₀ = p + 10` (`58`): the number
  of Taylor terms `Ne = 6 (|NE|/DE + 1) + P₀` (`72`), `2^{Qe}` with `Qe = Ne + P₀` (`71`), the argument
  `z = ⌊|NE| 2^{Qe}/DE⌋` (`70`), `expFix Qe z Ne` (`74`, the program `expP` renamed onto `66, 70–75`), and the
  fraction `En/Ed = expQ Qe Ne NE DE` (`67`/`68`) by the sign of `NE` (`expoP_HT`, `expo_frac`, `fpE_eq`).
-/
import RegularSampling.Machine.RM.FpCum

namespace RegularSampling

namespace RM

namespace HL

open Num Finset

/-! ### Math -/

section Vals

variable (NE DE : ℤ) (P0 : ℕ)

/-- The number of Taylor terms. -/
def eNe : ℕ := 6 * (NE.natAbs / DE.toNat + 1) + P0

/-- The fixed-point precision. -/
def eQe : ℕ := eNe NE DE P0 + P0

/-- The fixed-point argument. -/
def eZ : ℕ := NE.natAbs * 2 ^ eQe NE DE P0 / DE.toNat

/-- The numerator of `e^{NE/DE}`. -/
def eEn : ℕ := if NE < 0 then 2 ^ eQe NE DE P0 else expFix (eQe NE DE P0) (eZ NE DE P0) (eNe NE DE P0)

/-- The denominator of `e^{NE/DE}`. -/
def eEd : ℕ := if NE < 0 then expFix (eQe NE DE P0) (eZ NE DE P0) (eNe NE DE P0) else 2 ^ eQe NE DE P0

theorem eNe_pos : 1 ≤ eNe NE DE P0 := by unfold eNe; generalize NE.natAbs / DE.toNat = q; omega

theorem eEd_pos : 0 < eEd NE DE P0 := by
  unfold eEd; split_ifs
  · exact expFix_pos _ _ _ (eNe_pos NE DE P0)
  · positivity

/-- **The fraction is `expQ`.** -/
theorem expo_frac : ((eEn NE DE P0 : ℕ) : ℚ) / (eEd NE DE P0 : ℕ) =
    expQ (eQe NE DE P0) (eNe NE DE P0) NE DE.toNat := by
  unfold eEn eEd expQ eZ
  by_cases h : NE < 0
  · rw [if_pos h, if_pos h, if_neg (not_le.2 h)]; push_cast; rfl
  · rw [if_neg h, if_neg h, if_pos (not_lt.1 h)]; push_cast; rfl

end Vals

/-- **`fpE` as the fraction's value**, with `P₀ = p + 10`. -/
theorem fpE_eq {m : ℕ} (c₀ L ℓ₀ r₀ : ℕ) (y : Fin m → ℕ) (p : ℕ) :
    fpE c₀ L ℓ₀ r₀ y p = ((eEn (fpNE c₀ L ℓ₀ r₀ y p) (fpDE c₀ L ℓ₀ r₀ y p) (p + 10) : ℕ) : ℚ) /
      (eEd (fpNE c₀ L ℓ₀ r₀ y p) (fpDE c₀ L ℓ₀ r₀ y p) (p + 10) : ℕ) := by
  rw [expo_frac]
  have h1 : fpNe c₀ L ℓ₀ r₀ y p = eNe (fpNE c₀ L ℓ₀ r₀ y p) (fpDE c₀ L ℓ₀ r₀ y p) (p + 10) := by
    unfold fpNe eNe; omega
  have h2 : fpQe c₀ L ℓ₀ r₀ y p = eQe (fpNE c₀ L ℓ₀ r₀ y p) (fpDE c₀ L ℓ₀ r₀ y p) (p + 10) := by
    unfold fpQe eQe; rw [h1]; omega
  unfold fpE; rw [h1, h2]

/-! ### Expressions -/

/-- `|e|`. -/
def qA (e : E) : E := qI (ql e (qc 0)) (qs (qc 0) e) e

section Exprs

variable {ρ : List ℤ} {σ : St 96 24} {L K μ : ℕ}

@[simp] theorem ev_qA (e : E) : (qA e).ev ρ σ = |e.ev ρ σ| := by
  unfold qA; rw [ev_qI, ev_ql, ev_qs, ev_qc]
  by_cases h : e.ev ρ σ < 0
  · rw [if_pos h, if_pos one_ne_zero, abs_of_neg h, zero_sub]
  · rw [if_neg h, if_neg (by simp), abs_of_nonneg (not_lt.1 h)]

theorem Sd_qA {e : E} (h : e.Sd L K μ ρ σ) : (qA e).Sd L K μ ρ σ := by
  simp only [qA, Sd_qI, Sd_ql, Sd_qs, Sd_qc, abs_zero]
  exact ⟨⟨h, by positivity⟩, fun _ => ⟨by positivity, h⟩, fun _ => h⟩

/-- `Ne = 6 (|NE|/DE + 1) + P₀`. -/
def neE : E := qa (qm (qc 6) (qa (qdv (qA (qv 48)) (qv 49)) (qc 1))) (qv 58)

/-- `2^{Ne + P₀}`. -/
def p2E : E := qP (qa (qv 72) (qv 58)) (qc 2)

/-- `⌊|NE| 2^{Qe} / DE⌋`. -/
def zE : E := qdv (qm (qA (qv 48)) (qv 71)) (qv 49)

/-- The numerator by the sign of `NE`. -/
def enE : E := qI (ql (qv 48) (qc 0)) (qv 71) (qv 74)

/-- The denominator by the sign of `NE`. -/
def edE : E := qI (ql (qv 48) (qc 0)) (qv 74) (qv 71)

variable {NE DE : ℤ} {P0 : ℕ}

theorem abs_div_cast (hDE : 0 < DE) : |NE| / DE = ((NE.natAbs / DE.toNat : ℕ) : ℤ) := by
  rw [Int.natCast_div, Int.natCast_natAbs, Int.toNat_of_nonneg hDE.le]

theorem ev_neE (hDE : 0 < DE) (h48 : σ.s 48 = NE) (h49 : σ.s 49 = DE) (h58 : σ.s 58 = P0) :
    neE.ev ρ σ = (eNe NE DE P0 : ℤ) := by
  simp only [neE, ev_qa, ev_qm, ev_qc, ev_qdv, ev_qA, ev_qv, h48, h49, h58, abs_div_cast hDE, eNe]
  push_cast; ring

theorem ev_p2E (h72 : σ.s 72 = (eNe NE DE P0 : ℤ)) (h58 : σ.s 58 = P0) :
    p2E.ev ρ σ = 2 ^ eQe NE DE P0 := by
  simp only [p2E, ev_qP, ev_qa, ev_qv, ev_qc, h72, h58, prod_const, card_range, eQe]
  rw [show ((eNe NE DE P0 : ℤ) + (P0 : ℤ)) = ((eNe NE DE P0 + P0 : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]

theorem ev_zE (hDE : 0 < DE) (h48 : σ.s 48 = NE) (h49 : σ.s 49 = DE) (h71 : σ.s 71 = 2 ^ eQe NE DE P0) :
    zE.ev ρ σ = (eZ NE DE P0 : ℤ) := by
  simp only [zE, ev_qdv, ev_qm, ev_qA, ev_qv, h48, h49, h71, eZ]
  rw [Int.natCast_div, Int.toNat_of_nonneg hDE.le]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Int.natCast_natAbs]

theorem ev_enE (h48 : σ.s 48 = NE) (h71 : σ.s 71 = 2 ^ eQe NE DE P0)
    (h74 : σ.s 74 = expFix (eQe NE DE P0) (eZ NE DE P0) (eNe NE DE P0)) :
    enE.ev ρ σ = (eEn NE DE P0 : ℤ) := by
  simp only [enE, ev_qI, ev_ql, ev_qv, ev_qc, h48, h71, h74, eEn]
  by_cases h : NE < 0
  · rw [if_pos h, if_pos one_ne_zero, if_pos h]; push_cast; rfl
  · rw [if_neg h, if_neg (by simp), if_neg h]

theorem ev_edE (h48 : σ.s 48 = NE) (h71 : σ.s 71 = 2 ^ eQe NE DE P0)
    (h74 : σ.s 74 = expFix (eQe NE DE P0) (eZ NE DE P0) (eNe NE DE P0)) :
    edE.ev ρ σ = (eEd NE DE P0 : ℤ) := by
  simp only [edE, ev_qI, ev_ql, ev_qv, ev_qc, h48, h71, h74, eEd]
  by_cases h : NE < 0
  · rw [if_pos h, if_pos one_ne_zero, if_pos h]
  · rw [if_neg h, if_neg (by simp), if_neg h]; push_cast; rfl

end Exprs

/-! ### Side conditions -/

/-- The size hypotheses of the exponential block: every leaf below `2^μ`, the fold count below `K`. -/
structure ExpoB (NE DE : ℤ) (P0 K μ : ℕ) : Prop where
  hDE : 0 < DE
  hμ1 : 1 ≤ μ
  hKμ : K ≤ 2 ^ μ
  hK : eQe NE DE P0 ≤ K
  hNE : |NE| ≤ 2 ^ μ
  hDEμ : DE ≤ 2 ^ μ
  hc : 6 + P0 ≤ 2 ^ μ
  hQ : 2 ^ eQe NE DE P0 ≤ 2 ^ μ
  hF : expFix (eQe NE DE P0) (eZ NE DE P0) (eNe NE DE P0) ≤ 2 ^ μ

section Side

variable {NE DE : ℤ} {P0 K μ L : ℕ} {σ : St 96 24}

theorem ExpoB.lit (B : ExpoB NE DE P0 K μ) {v : ℕ} (hv : v ≤ 6 + P0) : |(v : ℤ)| ≤ 2 ^ μ :=
  leaf_nat (le_trans hv B.hc)

theorem ExpoB.ne_le (B : ExpoB NE DE P0 K μ) : eNe NE DE P0 ≤ 2 ^ μ := by
  have h1 : eNe NE DE P0 < 2 ^ eQe NE DE P0 :=
    lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by unfold eQe; omega))
  have := B.hQ; omega

theorem Sd_neE (B : ExpoB NE DE P0 K μ) (h48 : σ.s 48 = NE) (h49 : σ.s 49 = DE) (h58 : σ.s 58 = P0) :
    neE.Sd L K μ [] σ := by
  simp only [neE, Sd_qa, Sd_qm, Sd_qdv, Sd_qc, Sd_qv, h48, h49, h58]
  refine ⟨⟨by simpa using B.lit (v := 6) (by omega), ⟨Sd_qA (by simpa [h48] using B.hNE), by
    rw [abs_of_pos B.hDE]; exact B.hDEμ, by simpa [h49] using B.hDE⟩, by simpa using B.lit (v := 1) (by omega)⟩,
    B.lit (by omega)⟩

theorem Sd_p2E (B : ExpoB NE DE P0 K μ) (h72 : σ.s 72 = (eNe NE DE P0 : ℤ)) (h58 : σ.s 58 = P0) :
    p2E.Sd L K μ [] σ := by
  simp only [p2E, Sd_qP, Sd_qa, Sd_qv, Sd_qc, ev_qa, ev_qv, h72, h58]
  rw [show ((eNe NE DE P0 : ℤ) + (P0 : ℤ)) = ((eNe NE DE P0 + P0 : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
  exact ⟨⟨leaf_nat B.ne_le, B.lit (by omega)⟩, B.hK, fun _ _ => by simpa using B.lit (v := 2) (by omega)⟩

theorem Sd_zE (B : ExpoB NE DE P0 K μ) (h48 : σ.s 48 = NE) (h49 : σ.s 49 = DE)
    (h71 : σ.s 71 = 2 ^ eQe NE DE P0) : zE.Sd L K μ [] σ := by
  simp only [zE, Sd_qdv, Sd_qm, Sd_qv, ev_qv, h48, h49, h71]
  refine ⟨⟨Sd_qA (by simpa [h48] using B.hNE), ?_⟩, by rw [abs_of_pos B.hDE]; exact B.hDEμ, B.hDE⟩
  rw [abs_of_pos (by positivity)]; exact_mod_cast B.hQ

theorem Sd_enE (B : ExpoB NE DE P0 K μ) (h48 : σ.s 48 = NE) (h71 : σ.s 71 = 2 ^ eQe NE DE P0)
    (h74 : σ.s 74 = expFix (eQe NE DE P0) (eZ NE DE P0) (eNe NE DE P0)) : enE.Sd L K μ [] σ := by
  simp only [enE, Sd_qI, Sd_ql, Sd_qv, Sd_qc, abs_zero, h48, h71, h74]
  refine ⟨⟨B.hNE, by positivity⟩, fun _ => ?_, fun _ => leaf_nat B.hF⟩
  rw [abs_of_pos (by positivity)]; exact_mod_cast B.hQ

theorem Sd_edE (B : ExpoB NE DE P0 K μ) (h48 : σ.s 48 = NE) (h71 : σ.s 71 = 2 ^ eQe NE DE P0)
    (h74 : σ.s 74 = expFix (eQe NE DE P0) (eZ NE DE P0) (eNe NE DE P0)) : edE.Sd L K μ [] σ := by
  simp only [edE, Sd_qI, Sd_ql, Sd_qv, Sd_qc, abs_zero, h48, h71, h74]
  refine ⟨⟨B.hNE, by positivity⟩, fun _ => leaf_nat B.hF, fun _ => ?_⟩
  rw [abs_of_pos (by positivity)]; exact_mod_cast B.hQ

end Side

/-! ### The program -/

/-- The exponential's variables: argument `70`, `2^Q` in `71`, `N` in `72`, result `74`. -/
def fXe : Fin 7 → Fin 96 := ![70, 71, 72, 73, 74, 75, 66]

theorem fXe_inj : Function.Injective fXe := by decide

/-- `74 := expFix Q (70) N`. -/
def expXe : HS 96 24 := expP.rename fXe gX

theorem expXe_HT {O L Q z N : ℕ} (hB : expB Q z N < O) :
    HT O L (fun τ : St 96 24 => τ.s 70 = z ∧ τ.s 71 = 2 ^ Q ∧ τ.s 72 = N) expXe
      (fun τ => τ.s 74 = expFix Q z N) (180 + N * 412) :=
  ((expP_HT (L := L) hB).rename fXe_inj gX_inj (R := fun _ => True) (fun _ _ _ => trivial)).conseq
    (fun τ h => ⟨h, trivial⟩) (fun τ h => h.1) le_rfl

theorem expXe_wS : ∀ x : Fin 96, x.val ≠ 66 → x.val ≠ 73 → x.val ≠ 74 → x.val ≠ 75 → expXe.wS x = false := by
  decide

theorem expXe_wA (B : Fin 24) : expXe.wA B = false := by revert B; decide

/-- **The exponential block**: `Ne`, `2^{Qe}`, `z`, `expFix`, then `En` (`67`) and `Ed` (`68`). -/
def expoP : HS 96 24 :=
  .seq (asgP 72 76 neE) (.seq (asgP 71 76 p2E) (.seq (asgP 70 76 zE) (.seq expXe
    (.seq (asgP 67 76 enE) (asgP 68 76 edE)))))

theorem expo_chk : neE.gv 76 = true ∧ neE.lc 0 = true ∧ 76 + neE.dep ≤ 96 ∧ neE.ni = true ∧
    p2E.gv 76 = true ∧ p2E.lc 0 = true ∧ 76 + p2E.dep ≤ 96 ∧ p2E.ni = true ∧
    zE.gv 76 = true ∧ zE.lc 0 = true ∧ 76 + zE.dep ≤ 96 ∧ zE.ni = true ∧
    enE.gv 76 = true ∧ enE.lc 0 = true ∧ 76 + enE.dep ≤ 96 ∧ enE.ni = true ∧
    edE.gv 76 = true ∧ edE.lc 0 = true ∧ 76 + edE.dep ≤ 96 ∧ edE.ni = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩ <;>
  simp [neE, p2E, zE, enE, edE, qA, qdv, qc, qI, ql, qP, qv, qs, qa, qm, Ex.dep]

/-- The bounds on `O` for the exponential block. -/
structure ExpoO (NE DE : ℤ) (P0 K μ O : ℕ) : Prop where
  hn : (2 : ℤ) ^ (μ * neE.WA K) < O
  hp : (2 : ℤ) ^ (μ * p2E.WA K) < O
  hz : (2 : ℤ) ^ (μ * zE.WA K) < O
  he : (2 : ℤ) ^ (μ * enE.WA K) < O
  hd : (2 : ℤ) ^ (μ * edE.WA K) < O
  hB : expB (eQe NE DE P0) (eZ NE DE P0) (eNe NE DE P0) < O

/-- A predicate on the variables below `66` and the arrays. -/
def ExpoStable (R : St 96 24 → Prop) : Prop :=
  ∀ σ τ, R σ → (∀ y : Fin 96, y.val < 66 → τ.s y = σ.s y) → (∀ B, τ.A B = σ.A B) → R τ

/-- The operation count of the exponential block. -/
def expoS (NE DE : ℤ) (P0 K L : ℕ) : ℕ :=
  (neE.cb K L + 80) + ((p2E.cb K L + 80) + ((zE.cb K L + 80) + ((180 + eNe NE DE P0 * 412) +
    ((enE.cb K L + 80) + (edE.cb K L + 80)))))

/-- **The exponential block** computes `En/Ed = e^{NE/DE}` (`expQ`) into `67`/`68`. -/
theorem expoP_HT {O : ℕ} (hO1 : 1 ≤ O) {NE DE : ℤ} {P0 K μ L : ℕ} (B : ExpoB NE DE P0 K μ)
    (HO : ExpoO NE DE P0 K μ O) {R : St 96 24 → Prop} (hR : ExpoStable R)
    (hRv : ∀ σ, R σ → σ.s 48 = NE ∧ σ.s 49 = DE ∧ σ.s 58 = P0) :
    HT O L R expoP (fun σ => R σ ∧ σ.s 67 = (eEn NE DE P0 : ℤ) ∧ σ.s 68 = (eEd NE DE P0 : ℤ))
      (expoS NE DE P0 K L) := by
  obtain ⟨ng, nl, nd, nn, pg, pl, pd, pn, zg, zl, zd, zn, eg, el, ed, en, dg, dl, dd, dn⟩ := expo_chk
  have hR' : ∀ x : Fin 96, 66 ≤ x.val → ∀ σ τ, R σ → (∀ y : Fin 96, y.val < 76 → y ≠ x → τ.s y = σ.s y) →
      τ.A = σ.A → R τ := fun x hx σ τ h hs hA =>
    hR σ τ h (fun y hy => hs y (by omega) (by rintro rfl; omega)) (fun B => congrFun hA B)
  have a1 : HT O L R (asgP 72 76 neE) (fun τ => R τ ∧ τ.s 72 = (eNe NE DE P0 : ℤ)) (neE.cb K L + 80) :=
    asg_HT hO1 76 K 76 72 neE R R _ ng nl le_rfl nd
      (fun σ h => by
        obtain ⟨h48, h49, h58⟩ := hRv σ h
        exact ⟨Ex.ok_of_sdW nn B.hμ1 (Ex.envB0 μ) B.hKμ (Sd_neE B h48 h49 h58) (Ex.envZ0 μ) HO.hn,
          ev_neE B.hDE h48 h49 h58, h⟩)
      (hR' 72 (by decide))
  have a2 : HT O L (fun τ => R τ ∧ τ.s 72 = (eNe NE DE P0 : ℤ)) (asgP 71 76 p2E)
      (fun τ => (R τ ∧ τ.s 72 = (eNe NE DE P0 : ℤ)) ∧ τ.s 71 = 2 ^ eQe NE DE P0) (p2E.cb K L + 80) :=
    asg_HT hO1 76 K 76 71 p2E _ _ _ pg pl le_rfl pd
      (fun σ h => by
        obtain ⟨-, -, h58⟩ := hRv σ h.1
        exact ⟨Ex.ok_of_sdW pn B.hμ1 (Ex.envB0 μ) B.hKμ (Sd_p2E B h.2 h58) (Ex.envZ0 μ) HO.hp,
          ev_p2E h.2 h58, h⟩)
      (fun σ τ h hs hA => ⟨hR' 71 (by decide) σ τ h.1 hs hA, (hs 72 (by decide) (by decide)).trans h.2⟩)
  have a3 : HT O L (fun τ => (R τ ∧ τ.s 72 = (eNe NE DE P0 : ℤ)) ∧ τ.s 71 = 2 ^ eQe NE DE P0) (asgP 70 76 zE)
      (fun τ => ((R τ ∧ τ.s 72 = (eNe NE DE P0 : ℤ)) ∧ τ.s 71 = 2 ^ eQe NE DE P0) ∧
        τ.s 70 = (eZ NE DE P0 : ℤ)) (zE.cb K L + 80) :=
    asg_HT hO1 76 K 76 70 zE _ _ _ zg zl le_rfl zd
      (fun σ h => by
        obtain ⟨h48, h49, -⟩ := hRv σ h.1.1
        exact ⟨Ex.ok_of_sdW zn B.hμ1 (Ex.envB0 μ) B.hKμ (Sd_zE B h48 h49 h.2) (Ex.envZ0 μ) HO.hz,
          ev_zE B.hDE h48 h49 h.2, h⟩)
      (fun σ τ h hs hA => ⟨⟨hR' 70 (by decide) σ τ h.1.1 hs hA, (hs 72 (by decide) (by decide)).trans h.1.2⟩,
        (hs 71 (by decide) (by decide)).trans h.2⟩)
  have e4 := (expXe_HT (L := L) (Q := eQe NE DE P0) (z := eZ NE DE P0) (N := eNe NE DE P0) HO.hB).frame
    (R := fun τ => R τ ∧ τ.s 71 = 2 ^ eQe NE DE P0) (fun σ ⟨hσ, h71⟩ => by
      refine ⟨hR σ _ hσ (fun y hy => exec_s_frame y expXe σ (expXe_wS y (by omega) (by omega) (by omega) (by omega)))
        (fun B => exec_A_frame B expXe σ (expXe_wA B)), ?_⟩
      rw [exec_s_frame 71 expXe σ (expXe_wS 71 (by decide) (by decide) (by decide) (by decide))]; exact h71)
  have a5 : HT O L (fun τ => τ.s 74 = (expFix (eQe NE DE P0) (eZ NE DE P0) (eNe NE DE P0) : ℤ) ∧
        (R τ ∧ τ.s 71 = 2 ^ eQe NE DE P0)) (asgP 67 76 enE)
      (fun τ => (τ.s 74 = (expFix (eQe NE DE P0) (eZ NE DE P0) (eNe NE DE P0) : ℤ) ∧
        (R τ ∧ τ.s 71 = 2 ^ eQe NE DE P0)) ∧ τ.s 67 = (eEn NE DE P0 : ℤ)) (enE.cb K L + 80) :=
    asg_HT hO1 76 K 76 67 enE _ _ _ eg el le_rfl ed
      (fun σ h => by
        obtain ⟨h48, -, -⟩ := hRv σ h.2.1
        exact ⟨Ex.ok_of_sdW en B.hμ1 (Ex.envB0 μ) B.hKμ (Sd_enE B h48 h.2.2 h.1) (Ex.envZ0 μ) HO.he,
          ev_enE h48 h.2.2 h.1, h⟩)
      (fun σ τ h hs hA => ⟨(hs 74 (by decide) (by decide)).trans h.1,
        hR' 67 (by decide) σ τ h.2.1 hs hA, (hs 71 (by decide) (by decide)).trans h.2.2⟩)
  have a6 : HT O L (fun τ => (τ.s 74 = (expFix (eQe NE DE P0) (eZ NE DE P0) (eNe NE DE P0) : ℤ) ∧
        (R τ ∧ τ.s 71 = 2 ^ eQe NE DE P0)) ∧ τ.s 67 = (eEn NE DE P0 : ℤ)) (asgP 68 76 edE)
      (fun τ => (R τ ∧ τ.s 67 = (eEn NE DE P0 : ℤ)) ∧ τ.s 68 = (eEd NE DE P0 : ℤ)) (edE.cb K L + 80) :=
    asg_HT hO1 76 K 76 68 edE _ _ _ dg dl le_rfl dd
      (fun σ h => by
        obtain ⟨h48, -, -⟩ := hRv σ h.1.2.1
        exact ⟨Ex.ok_of_sdW dn B.hμ1 (Ex.envB0 μ) B.hKμ (Sd_edE B h48 h.1.2.2 h.1.1) (Ex.envZ0 μ) HO.hd,
          ev_edE h48 h.1.2.2 h.1.1, h.1.2.1, h.2⟩)
      (fun σ τ h hs hA => ⟨hR' 68 (by decide) σ τ h.1 hs hA, (hs 67 (by decide) (by decide)).trans h.2⟩)
  refine (HT.seq hO1 a1 (HT.seq hO1 a2 (HT.seq hO1 a3 (HT.seq hO1
    (e4.pre fun τ h => ⟨⟨h.2, h.1.2, h.1.1.2⟩, h.1.1.1, h.1.2⟩) (HT.seq hO1 a5 a6))))).post
    fun τ h => ⟨h.1.1, h.1.2, h.2⟩

end HL

end RM

end RegularSampling
