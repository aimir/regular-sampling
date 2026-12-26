/-
  Certified numerics on the machine: the integer square root, bit by bit (layout `HS 96 24`).

  With `S` in `74` and `Bc` in `75` (`S < 4^Bc`): `61 := 2^Bc`, `62 := 0`, then `Bc` rounds (counter `60`) of
  `61 := 61 / 2; 62 := 62 + 61` if `(62 + 61)² ≤ S`. After round `i`, `61 = 2^{Bc−i}` and
  `62 = 2^{Bc−i} ⌊√S / 2^{Bc−i}⌋` (`sqStep_eq`), so at the end `62 = Nat.sqrt S` (`sqrtP_HT`).
-/
import RegularSampling.Machine.RM.FpPi

namespace RegularSampling

namespace RM

namespace HL

open Num Finset

/-! ### Math -/

/-- **One bit of the square root**: from `2q ⌊s/(2q)⌋` to `q ⌊s/q⌋`, `s = ⌊√S⌋`. -/
theorem sqStep_eq (S q : ℕ) (hq : 0 < q) :
    (if S < (2 * q * (Nat.sqrt S / (2 * q)) + q) * (2 * q * (Nat.sqrt S / (2 * q)) + q) then
      2 * q * (Nat.sqrt S / (2 * q)) else 2 * q * (Nat.sqrt S / (2 * q)) + q) = q * (Nat.sqrt S / q) := by
  have h1 : Nat.sqrt S / (2 * q) = Nat.sqrt S / q / 2 := by rw [Nat.div_div_eq_div_mul, mul_comm]
  rw [h1]
  have hcond : S < (2 * q * (Nat.sqrt S / q / 2) + q) * (2 * q * (Nat.sqrt S / q / 2) + q) ↔
      ¬ (2 * (Nat.sqrt S / q / 2) + 1 ≤ Nat.sqrt S / q) := by
    rw [← not_le, ← Nat.le_sqrt, show 2 * q * (Nat.sqrt S / q / 2) + q = (2 * (Nat.sqrt S / q / 2) + 1) * q by ring,
      ← Nat.le_div_iff_mul_le hq]
  generalize Nat.sqrt S / q = a at hcond ⊢
  by_cases h : 2 * (a / 2) + 1 ≤ a
  · rw [if_neg (by rw [hcond]; exact not_not.2 h)]
    have e : 2 * (a / 2) + 1 = a := by omega
    calc 2 * q * (a / 2) + q = q * (2 * (a / 2) + 1) := by ring
      _ = q * a := by rw [e]
  · rw [if_pos (by rw [hcond]; exact h)]
    have e : 2 * (a / 2) = a := by omega
    calc 2 * q * (a / 2) = q * (2 * (a / 2)) := by ring
      _ = q * a := by rw [e]

theorem sqrt_div_two_pow {S B : ℕ} (hS : S < 4 ^ B) : 2 ^ B * (Nat.sqrt S / 2 ^ B) = 0 := by
  have : Nat.sqrt S < 2 ^ B := Nat.sqrt_lt'.2 (by rw [← pow_mul, mul_comm, pow_mul]; simpa using hS)
  rw [Nat.div_eq_of_lt this, mul_zero]

/-! ### Expressions -/

/-- `2^{Bc}`. -/
def sq0E : E := qP (qv 75) (qc 2)
/-- `61 / 2`. -/
def hlfE : E := qdv (qv 61) (qc 2)
/-- The new root: `62 + 61` if `(62 + 61)² ≤ S`. -/
def stE : E := qI (ql (qv 74) (qm (qa (qv 62) (qv 61)) (qa (qv 62) (qv 61)))) (qv 62) (qa (qv 62) (qv 61))

/-- The loop body. -/
def sqBody : HS 96 24 := .seq (asgP 61 76 hlfE) (asgP 62 76 stE)

/-- **The square root block**: `62 := Nat.sqrt (74)` with `Bc` (`75`) rounds. -/
def sqrtP : HS 96 24 := .seq (asgP 61 76 sq0E) (.seq (asgP 62 76 (qc 0)) (.loop 60 (.v 75) sqBody))

theorem sq_chk : sq0E.gv 76 = true ∧ sq0E.lc 0 = true ∧ 76 + sq0E.dep ≤ 96 ∧ sq0E.ni = true ∧
    hlfE.gv 76 = true ∧ hlfE.lc 0 = true ∧ 76 + hlfE.dep ≤ 96 ∧ hlfE.ni = true ∧
    stE.gv 76 = true ∧ stE.lc 0 = true ∧ 76 + stE.dep ≤ 96 ∧ stE.ni = true ∧
    (qc 0 : E).gv 76 = true ∧ (qc 0 : E).lc 0 = true ∧ 76 + (qc 0 : E).dep ≤ 96 ∧ (qc 0 : E).ni = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩ <;>
  simp [sq0E, hlfE, stE, qdv, qc, qI, ql, qP, qv, qa, qm, Ex.dep]

/-- The size hypotheses of the square root block. -/
structure SqB (S Bc K μ : ℕ) : Prop where
  hμ1 : 1 ≤ μ
  hKμ : K ≤ 2 ^ μ
  hBK : Bc ≤ K
  hS : S < 4 ^ Bc
  hSμ : S ≤ 2 ^ μ
  hBμ : 2 ^ Bc ≤ 2 ^ μ

/-- The bounds on `O` for the square root block. -/
structure SqO (K μ O : ℕ) : Prop where
  h0 : (2 : ℤ) ^ (μ * sq0E.WA K) < O
  hh : (2 : ℤ) ^ (μ * hlfE.WA K) < O
  hs : (2 : ℤ) ^ (μ * stE.WA K) < O
  hc : (2 : ℤ) ^ (μ * 2) < O

/-- The round invariant. -/
def SqI (R : St 96 24 → Prop) (S Bc j : ℕ) (τ : St 96 24) : Prop :=
  R τ ∧ τ.s 60 = j ∧ τ.s 61 = ((2 ^ (Bc - j) : ℕ) : ℤ) ∧
    τ.s 62 = ((2 ^ (Bc - j) * (Nat.sqrt S / 2 ^ (Bc - j)) : ℕ) : ℤ)

/-- The operation count of the square root block. -/
def sqS (Bc K L : ℕ) : ℕ :=
  (sq0E.cb K L + 80) + (((qc 0 : E).cb K L + 80) + (20 + Bc * ((hlfE.cb K L + 80) + (stE.cb K L + 80) + 12)))

theorem sqrtP_HT {O : ℕ} (hO1 : 1 ≤ O) {S Bc K μ L : ℕ} (B : SqB S Bc K μ) (HO : SqO K μ O)
    {R : St 96 24 → Prop} (hR : VStable {60, 61, 62} R) (hRv : ∀ σ, R σ → σ.s 74 = S ∧ σ.s 75 = Bc) :
    HT O L R sqrtP (fun σ => R σ ∧ σ.s 62 = (Nat.sqrt S : ℤ)) (sqS Bc K L) := by
  obtain ⟨g0, l0, d0, n0, gh, lh, dh, nh, gs, ls, ds, ns, gc, lc, dc, nc⟩ := sq_chk
  have hμO : (2 : ℤ) ^ μ < O := lt_of_le_of_lt (two_pow_mono (by omega)) HO.hc
  have hμO' : 2 ^ μ < O := by exact_mod_cast hμO
  have hBμ := B.hBμ
  have hB2 : Bc < 2 ^ μ := lt_of_lt_of_le Nat.lt_two_pow_self B.hBμ
  have hs2 : Nat.sqrt S < 2 ^ Bc :=
    Nat.sqrt_lt'.2 (by rw [← pow_mul, mul_comm, pow_mul]; simpa using B.hS)
  have l2 : |(2 : ℤ)| ≤ 2 ^ μ := by
    rw [abs_two]; exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) B.hμ1)
  -- the initialization
  have a1 : HT O L R (asgP 61 76 sq0E) (fun τ => R τ ∧ τ.s 61 = ((2 ^ Bc : ℕ) : ℤ)) (sq0E.cb K L + 80) :=
    asg_HT hO1 76 K 76 61 sq0E R R _ g0 l0 le_rfl d0
      (fun σ h => by
        obtain ⟨-, h75⟩ := hRv σ h
        have sd : sq0E.Sd L K μ [] σ := by
          simp only [sq0E, Sd_qP, Sd_qv, Sd_qc, ev_qv, h75, Int.toNat_natCast]
          exact ⟨leaf_nat hB2.le, B.hBK, fun _ _ => l2⟩
        refine ⟨Ex.ok_of_sdW n0 B.hμ1 (Ex.envB0 μ) B.hKμ sd (Ex.envZ0 μ) HO.h0, ?_, h⟩
        simp only [sq0E, ev_qP, ev_qv, ev_qc, h75, Int.toNat_natCast, prod_const, card_range]; push_cast; rfl)
      (hR.asg 61 (by simp))
  have a2 : HT O L (fun τ => R τ ∧ τ.s 61 = ((2 ^ Bc : ℕ) : ℤ)) (asgP 62 76 (qc 0))
      (fun τ => (R τ ∧ τ.s 61 = ((2 ^ Bc : ℕ) : ℤ)) ∧ τ.s 62 = 0) ((qc 0 : E).cb K L + 80) :=
    asg_HT hO1 76 K 76 62 (qc 0) _ _ _ gc lc le_rfl dc
      (fun σ h => ⟨Ex.ok_of_sdW nc B.hμ1 (Ex.envB0 μ) B.hKμ (by simp) (Ex.envZ0 μ)
        (lt_of_le_of_lt (two_pow_mono (by simp [qc, Ex.WA]; omega)) HO.hc), rfl, h⟩)
      (fun σ τ h hs hA => ⟨hR.asg 62 (by simp) σ τ h.1 hs hA, (hs 61 (by decide) (by decide)).trans h.2⟩)
  -- one round
  have hb : ∀ j < Bc, HT O L (SqI R S Bc j) sqBody
      (fun τ => |τ.s 60 + 1| < O ∧ SqI R S Bc (j + 1) (setS τ 60 (τ.s 60 + 1)))
      ((hlfE.cb K L + 80) + (stE.cb K L + 80)) := by
    intro j hj
    set q := 2 ^ (Bc - (j + 1)) with hq
    have hq2 : 2 ^ (Bc - j) = 2 * q := by rw [hq, ← pow_succ']; congr 1; omega
    have hqB : 2 * q ≤ 2 ^ Bc := by rw [← hq2]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hq0 : 0 < q := by positivity
    have b1 : HT O L (SqI R S Bc j) (asgP 61 76 hlfE)
        (fun τ => (R τ ∧ τ.s 60 = j ∧ τ.s 62 = ((2 * q * (Nat.sqrt S / (2 * q)) : ℕ) : ℤ)) ∧ τ.s 61 = (q : ℤ))
        (hlfE.cb K L + 80) :=
      asg_HT hO1 76 K 76 61 hlfE _ _ _ gh lh le_rfl dh
        (fun σ ⟨h, h60, h61, h62⟩ => by
          rw [hq2] at h61 h62
          have sd : hlfE.Sd L K μ [] σ := by
            simp only [hlfE, Sd_qdv, Sd_qv, Sd_qc, ev_qc, h61]
            refine ⟨?_, l2, by norm_num⟩
            rw [abs_of_nonneg (by positivity)]; exact_mod_cast hqB.trans B.hBμ
          refine ⟨Ex.ok_of_sdW nh B.hμ1 (Ex.envB0 μ) B.hKμ sd (Ex.envZ0 μ) HO.hh, ?_, h, h60, h62⟩
          simp only [hlfE, ev_qdv, ev_qv, ev_qc, h61]; push_cast
          exact Int.mul_ediv_cancel_left _ (by norm_num))
        (fun σ τ h hs hA => ⟨hR.asg 61 (by simp) σ τ h.1 hs hA, (hs 60 (by decide) (by decide)).trans h.2.1,
          (hs 62 (by decide) (by decide)).trans h.2.2⟩)
    have b2 : HT O L (fun τ => (R τ ∧ τ.s 60 = j ∧ τ.s 62 = ((2 * q * (Nat.sqrt S / (2 * q)) : ℕ) : ℤ)) ∧
          τ.s 61 = (q : ℤ)) (asgP 62 76 stE)
        (fun τ => (R τ ∧ τ.s 60 = j ∧ τ.s 61 = (q : ℤ)) ∧ τ.s 62 = ((q * (Nat.sqrt S / q) : ℕ) : ℤ))
        (stE.cb K L + 80) :=
      asg_HT hO1 76 K 76 62 stE _ _ _ gs ls le_rfl ds
        (fun σ ⟨⟨h, h60, h62⟩, h61⟩ => by
          obtain ⟨h74, -⟩ := hRv σ h
          have hr : 2 * q * (Nat.sqrt S / (2 * q)) ≤ Nat.sqrt S := Nat.mul_div_le _ _
          have hr' : 2 * q * (Nat.sqrt S / (2 * q)) < 2 ^ Bc := lt_of_le_of_lt hr hs2
          have sd : stE.Sd L K μ [] σ := by
            simp only [stE, Sd_qI, Sd_ql, Sd_qm, Sd_qa, Sd_qv, h74, h61, h62]
            have e1 : |((2 * q * (Nat.sqrt S / (2 * q)) : ℕ) : ℤ)| ≤ 2 ^ μ := leaf_nat (by omega)
            have e2 : |(q : ℤ)| ≤ 2 ^ μ := leaf_nat (by have := B.hBμ; omega)
            exact ⟨⟨leaf_nat B.hSμ, ⟨e1, e2⟩, e1, e2⟩, fun _ => e1, fun _ => ⟨e1, e2⟩⟩
          refine ⟨Ex.ok_of_sdW ns B.hμ1 (Ex.envB0 μ) B.hKμ sd (Ex.envZ0 μ) HO.hs, ?_, h, h60, h61⟩
          rw [← sqStep_eq S q hq0]
          simp only [stE, ev_qI, ev_ql, ev_qm, ev_qa, ev_qv, h74, h61, h62]
          generalize 2 * q * (Nat.sqrt S / (2 * q)) = a
          rw [show ((a : ℤ) + q) * (a + q) = (((a + q) * (a + q) : ℕ) : ℤ) by push_cast; ring]
          simp only [Nat.cast_lt]
          by_cases hc : S < (a + q) * (a + q) <;> simp [hc])
        (fun σ τ h hs hA => ⟨hR.asg 62 (by simp) σ τ h.1 hs hA, (hs 60 (by decide) (by decide)).trans h.2.1,
          (hs 61 (by decide) (by decide)).trans h.2.2⟩)
    refine (HT.seq hO1 b1 b2).post fun τ ⟨⟨h, h60, h61⟩, h62⟩ => ?_
    refine ⟨?_, ?_⟩
    · rw [h60, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]
      exact abs_natCast_lt (by omega)
    · refine ⟨hR.asg 60 (by simp) τ _ h (fun y _ hy => setS_s_ne τ hy _) rfl, ?_, ?_, ?_⟩
      · rw [setS_s_self, h60]; push_cast; rfl
      · rw [setS_s_ne τ (by decide), h61]
      · rw [setS_s_ne τ (by decide), h62]
  -- the loop
  have lp : HT O L (fun τ => (R τ ∧ τ.s 61 = ((2 ^ Bc : ℕ) : ℤ)) ∧ τ.s 62 = 0) (.loop 60 (.v 75) sqBody)
      (SqI R S Bc Bc) (20 + Bc * ((hlfE.cb K L + 80) + (stE.cb K L + 80) + 12)) :=
    HT.loop hO1 60 (.v 75) sqBody Bc _ (SqI R S Bc) (fun σ _ ⟨⟨h, h61⟩, h62⟩ => by
      obtain ⟨-, h75⟩ := hRv σ h
      simp only [Arg.eval_v, setS_s_ne σ (show (75 : Fin 96) ≠ 60 by decide), h75, Int.toNat_natCast]
      refine ⟨abs_natCast_lt (by omega), trivial, hR.asg 60 (by simp) σ _ h (fun y _ hy => setS_s_ne σ hy _) rfl,
        by simp, ?_, ?_⟩
      · rw [setS_s_ne σ (by decide), h61, Nat.sub_zero]
      · rw [setS_s_ne σ (by decide), h62, Nat.sub_zero, sqrt_div_two_pow B.hS]; rfl)
      hb (fun τ h => h)
  refine (HT.seq hO1 a1 (HT.seq hO1 a2 lp)).post fun τ hI => ⟨hI.1, ?_⟩
  rw [hI.2.2.2, Nat.sub_self, pow_zero, one_mul, Nat.div_one]

end HL

end RM

end RegularSampling
