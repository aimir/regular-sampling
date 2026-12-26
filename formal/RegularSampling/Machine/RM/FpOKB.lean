/-
  Certified numerics on the machine: the `F_p` program's size hypotheses hold (`fpOK`).

  The parameters: weights below `Ew = expB Q 2^W N`, determinant and adjugate below `Bd = 4^{m² + m P'}`, Laplacian
  below `Bn = m 4^{P'}`, moments below `Xmu`, fold counts below `Kf`, arrays of length `La`. The value exponent `Λ`
  is the sum of the sizes of all values a block reads, and the offset exponent `κ` is `Λ` times the sum of the
  expressions' syntactic factors plus the sizes of the remaining bounds and `coinκ`.
-/
import RegularSampling.Machine.RM.FpOKA

namespace RegularSampling

namespace RM

namespace HL

open Num Finset IM IM.CumAux

theorem le_two_pow_of_size_le {x e : ℕ} (h : Nat.size x ≤ e) : x ≤ 2 ^ e :=
  (Nat.lt_size_self x).le.trans (Nat.pow_le_pow_right (by norm_num) h)

theorem lt_two_pow_of_size_le {x e : ℕ} (h : Nat.size x ≤ e) : x < 2 ^ e :=
  (Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right (by norm_num) h)

theorem abs_le_two_pow_of_size_le {z : ℤ} {e : ℕ} (h : Nat.size z.natAbs ≤ e) : |z| ≤ 2 ^ e := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast le_two_pow_of_size_le h

theorem two_pow_lt_two_pow {a κ : ℕ} (h : a < κ) : (2 : ℤ) ^ a < ((2 ^ κ : ℕ) : ℤ) := by
  push_cast; exact pow_lt_pow_right₀ (by norm_num) h

/-- `2^k`, kept as an atom. -/
def twoPow (k : ℕ) : ℕ := 2 ^ k

namespace FpIn

variable (I : FpIn)

/-- The weights' bound. -/
def Ew : ℕ := expB I.P.Q (2 ^ I.P.W) I.P.N
/-- The determinant's bound. -/
def Bd : ℕ := 4 ^ (I.m * I.m + I.m * I.Pp)
/-- The Laplacian's bound. -/
def Bn : ℤ := ((I.m * (2 ^ I.Pp * 2 ^ I.Pp) : ℕ) : ℤ)
/-- The moments' bound. -/
def Xmu : ℕ := tT I.m I.ℓ₀ ^ I.r₀ * tmB I.ℓ₀ I.Pp I.r₀ I.Bd
/-- The square root's argument. -/
def S : ℕ := I.Vn * I.Vd * 4 ^ I.P0
/-- The exponential's numerator `expFix`. -/
def eF : ℕ := expFix (eQe I.NE I.DE I.P0) (eZ I.NE I.DE I.P0) (eNe I.NE I.DE I.P0)
/-- The fold counts' bound. -/
def Kf : ℕ := I.r₀ * I.ℓ₀ + I.ℓ₀ + 3 + I.Pp * (I.ℓ₀ + 2) + (I.ℓ₀ + I.r₀ + 1) + eQe I.NE I.DE I.P0 + 2 * I.Pp +
  I.n + I.P0 + I.Bc
/-- The array length. -/
def La : ℕ := I.n + 1 + I.m * I.m + I.r₀ * I.ℓ₀ * (I.r₀ * I.ℓ₀) + twoPow (I.r₀ * I.ℓ₀) + I.ℓ₀ * (I.ℓ₀ + 3) +
  I.r₀ * I.ℓ₀ + I.r₀ + 2

/-- **The value exponent.** -/
def Λ : ℕ := Nat.size I.Kf + Nat.size (tT I.m I.ℓ₀ ^ (I.r₀ + 1)) + Nat.size (4 * I.Bd) +
  Nat.size ((I.r₀ * I.ℓ₀ * (4 * I.Bd)) ^ (I.r₀ * I.ℓ₀)) + Nat.size ((4 * I.ℓ₀ + 6) ^ I.ℓ₀) +
  Nat.size ((I.r₀ * I.ℓ₀ + I.ℓ₀ + 3) ^ 2) + Nat.size ((2 ^ I.r₀ * I.Xmu) ^ I.r₀) + Nat.size I.Xmu +
  Nat.size I.Bd + Nat.size (I.j' + I.p₀ + I.c₁ + I.m + 10) + Nat.size I.NE.natAbs + Nat.size I.DE.toNat +
  Nat.size (2 ^ eQe I.NE I.DE I.P0) + Nat.size I.eF + Nat.size (pnZ I.Pp).natAbs + Nat.size (pdN I.Pp) +
  Nat.size I.Ew + Nat.size I.Mn + Nat.size I.Md + Nat.size I.En + Nat.size I.Ed + Nat.size I.Vn + Nat.size I.Vd +
  Nat.size I.S + Nat.size (2 ^ I.Bc) + Nat.size (239 + I.Pp) + Nat.size (I.m + I.Pp + I.P0 + 30) +
  Nat.size (6 + I.P0) + Nat.size (I.ℓ₀ + I.r₀ + 1) + I.Pp + I.r₀ * I.ℓ₀ + 3

/-- The sum of the expressions' syntactic factors. -/
def WAs (K : ℕ) : ℕ := (cvEnt I.ℓ₀ I.r₀).WA K + (hEnt (I.r₀ * I.ℓ₀)).WA K + (termE I.ℓ₀).WA K + powEnt.WA K +
  (tpEnt I.ℓ₀).WA K + (bpcEnt I.ℓ₀).WA K + (termE I.ℓ₀).W K + kapEnt.WA K + (numEE I.ℓ₀ I.r₀).WA K +
  (denEE I.ℓ₀ I.r₀).WA K + (p0E I.c₁ I.p₀).WA K + bcE.WA K + neE.WA K + p2E.WA K + zE.WA K + enE.WA K +
  edE.WA K + pnE.WA K + pdE.WA K + vnE.WA K + vdE.WA K + mnE.WA K + mdE.WA K + sE.WA K + fnE.WA K + fdE.WA K +
  sq0E.WA K + hlfE.WA K + stE.WA K + 4

/-- **The offset exponent.** -/
def κ : ℕ := I.Λ * I.WAs I.Kf + Nat.size (I.m + 1) + Nat.size (2 ^ I.Pp) +
  Nat.size (2 ^ I.Pp * (I.Ew * I.Ew) + 2 * (I.Ew * I.Ew) + I.m * I.m) +
  Nat.size (I.m * (2 ^ I.Pp * 2 ^ I.Pp) + 2 ^ I.Pp + I.m * I.m + 2) +
  Nat.size (4 * I.m ^ 2 * (I.m * (2 ^ I.Pp * 2 ^ I.Pp)) ^ 2 *
    (I.m.factorial * (I.m * (2 ^ I.Pp * 2 ^ I.Pp)) ^ I.m) ^ 2 + 4) +
  Nat.size (expB (eQe I.NE I.DE I.P0) (eZ I.NE I.DE I.P0) (eNe I.NE I.DE I.P0)) +
  Nat.size (I.p + I.p₀ * I.m + I.c₁ + I.p₀) + coinκ I.c₀ I.n I.j' + 1

/-- The block exponents, all `Λ`. -/
def μs : FpMu := ⟨I.Λ, I.Λ, I.Λ, I.Λ, I.Λ, I.Λ, I.Λ⟩

/-- The input hypotheses of the `F_p` program. -/
structure Inp (I : FpIn) (C : ℝ) : Prop where
  hn : 1 ≤ I.n
  hdn : I.d ≤ I.n
  hE : I.E < 2 ^ I.n
  hA : I.A < 2 ^ (I.n * I.n)
  hu : I.u < I.n
  hm : 7 ≤ I.m
  ht : Tame C I.yF
  hC : C + 2 ≤ I.c₀
  hℓ : Even I.ℓ₀
  hℓ3 : 3 ≤ I.ℓ₀
  hr : 1 ≤ I.r₀
  hL : 2 * Kall C I.m I.ℓ₀ I.r₀ ≤ 2 ^ I.Lf

theorem bW_pos : 1 ≤ I.bW := by rw [← I.fpBW_eq]; exact fpBW_pos _ _ _

theorem Bd_pos : 1 ≤ I.Bd := Nat.one_le_pow _ _ (by norm_num)

section Facts

variable {I} {C : ℝ} (H : I.Inp C)
include H

theorem Inp.hmn : I.m ≤ I.n := resL_len_le I.E I.n

theorem Inp.hP6 : 6 ≤ I.Pp := by show 6 ≤ I.j' + I.m + 6; omega

theorem Inp.beta : BetaOK I.P I.m I.n (2 ^ coinκ I.c₀ I.n I.j') (I.n + 1) :=
  (preParts I.c₀ I.n I.d I.E I.A I.u I.j' H.hn H.hdn H.hE H.hA H.hu).2.2.1

theorem Inp.ub_le (i : ℕ) (hi : i < I.m) : I.ub i ≤ 2 ^ I.P.W := by
  rw [I.ub_lt hi]; exact iterT_le _ _ H.beta.hLq _ _

theorem Inp.w_le (i : ℕ) (hi : i < I.m) : I.w i ≤ I.Ew :=
  (expFix_le_expB _ _ _).trans (expB_mono (H.ub_le i hi))

theorem Inp.bW_le : I.bW ≤ I.Ew := (expFix_le_expB _ _ _).trans (expB_mono H.beta.hLq)

theorem Inp.D_le : |I.D| ≤ (I.Bd : ℤ) := (I.bord_bounds H.hm H.ht H.hC H.hL).1

theorem Inp.Ad_le : ∀ j k, j < I.m → k < I.m → |I.Ad j k| ≤ (I.Bd : ℤ) := (I.bord_bounds H.hm H.ht H.hC H.hL).2

theorem Inp.tT_pos : 1 ≤ tT I.m I.ℓ₀ := by
  unfold tT
  have h1 : 1 ≤ I.ℓ₀ - 2 := by have := H.hℓ3; omega
  have h2 : 1 ≤ I.m * I.m := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := H.hm; omega) (by have := H.hm; omega))
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))

theorem Inp.Xmu_pos : 1 ≤ I.Xmu := by
  have hT := H.tT_pos
  have hℓ : 0 < I.ℓ₀ := by have := H.hℓ3; omega
  have hr : 0 < I.r₀ := H.hr
  have h1 : cnB I.ℓ₀ I.Pp ≠ 0 := by unfold cnB; positivity
  have h2 : I.Bd ≠ 0 := by have := I.Bd_pos; omega
  have h3 : I.ℓ₀ ^ I.ℓ₀ ≠ 0 := pow_ne_zero _ (by omega)
  have h4 : I.r₀ * I.ℓ₀ * (4 * I.Bd) ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
  unfold FpIn.Xmu tmB
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (Nat.mul_ne_zero (Nat.mul_ne_zero
    (Nat.mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) (pow_ne_zero _ h3)) (pow_ne_zero _ h4)))

theorem Inp.mu_le (s : ℕ) (hs : s ≤ I.r₀) : |I.mu s| ≤ (I.Xmu : ℤ) := by
  refine (numMuM_abs_le (by have := H.hm; omega) H.hℓ3 I.a_le I.Bd_pos H.Ad_le H.D_le).trans ?_
  have h1 : tT I.m I.ℓ₀ ^ s ≤ tT I.m I.ℓ₀ ^ I.r₀ := Nat.pow_le_pow_right H.tT_pos hs
  have h2 := tmB_mono I.ℓ₀ I.Pp I.Bd I.Bd_pos (by have := H.hℓ3; omega) hs
  exact_mod_cast Nat.mul_le_mul h1 h2

theorem Inp.kap_le (r : ℕ) (hr : r ≤ I.r₀) : |cumZ I.mu r| ≤ (((2 ^ I.r₀ * I.Xmu) ^ I.r₀ : ℕ) : ℤ) := by
  have hX : (1 : ℤ) ≤ I.Xmu := by exact_mod_cast H.Xmu_pos
  refine (cumZ_abs_le I.mu hX r (fun s _ hs => H.mu_le s (by omega))).trans ?_
  have hb : (1 : ℤ) ≤ 2 ^ r * I.Xmu := by
    have : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
    nlinarith
  push_cast
  calc ((2 : ℤ) ^ r * I.Xmu) ^ r ≤ (2 ^ I.r₀ * I.Xmu) ^ r :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr)
          (by positivity)) _
    _ ≤ (2 ^ I.r₀ * I.Xmu) ^ I.r₀ := pow_le_pow_right₀ (by
        have : (1 : ℤ) ≤ 2 ^ I.r₀ := one_le_pow₀ (by norm_num)
        nlinarith) hr

theorem Inp.DE_pos : 0 < I.DE := by
  obtain ⟨hε, -⟩ := Kall_eps H.hm H.hL I.p
  have hwl := wLo_pos C (show 2 ≤ I.m by have := H.hm; omega)
  rw [← I.fpDE_eq]
  exact fpDE_pos H.hm H.ht H.hC I.Lf I.ℓ₀ I.r₀ I.p (by linarith)

theorem Inp.y_le (j : ℕ) : I.y j ≤ I.n := by
  unfold FpIn.y; split_ifs
  · exact (Nat.sub_le _ _).trans H.hdn
  · omega

end Facts

/-- **The size hypotheses hold** at any offset exponent `κ' ≥ κ` and array bound `L ≥ La`. -/
theorem fpOK_ge {C : ℝ} (H : I.Inp C) {κ' L : ℕ} (hκκ : I.κ ≤ κ') (hLa : I.La ≤ L) :
    FpOK I (2 ^ κ') L I.Kf I.μs (2 ^ I.P.W) I.Ew I.Bd I.Bn := by
  have hLL := hLa
  unfold FpIn.La at hLL
  have hκs : ∀ x, Nat.size x ≤ I.κ → x < 2 ^ κ' := fun x h => lt_two_pow_of_size_le (h.trans hκκ)
  have hmn := H.hmn
  have hP6 := H.hP6
  have hm7 := H.hm
  have hℓ3 := H.hℓ3
  have hr := H.hr
  have hΛ : ∀ x, Nat.size x ≤ I.Λ → x ≤ 2 ^ I.Λ := fun x h => le_two_pow_of_size_le h
  have hΛz : ∀ x : ℕ, Nat.size x ≤ I.Λ → ((x : ℕ) : ℤ) ≤ 2 ^ I.Λ := fun x h => by exact_mod_cast hΛ x h
  have hκΛ : ∀ e, e ≤ I.WAs I.Kf → I.Λ * e < I.κ := fun e he => by
    have := Nat.mul_le_mul_left I.Λ he; unfold FpIn.κ; omega
  have hO : ∀ e, e ≤ I.WAs I.Kf → (2 : ℤ) ^ (I.Λ * e) < ((2 ^ κ' : ℕ) : ℤ) := fun e he =>
    two_pow_lt_two_pow ((hκΛ e he).trans_le hκκ)
  have hΛκ : I.Λ < I.κ := by have := hκΛ 1 (by unfold FpIn.WAs; omega); omega
  have hκ : ∀ x, Nat.size x ≤ I.Λ → x < 2 ^ κ' := fun x h => lt_two_pow_of_size_le (by omega)
  have hμ1 : 1 ≤ I.Λ := by unfold FpIn.Λ; omega
  have hKμ : I.Kf ≤ 2 ^ I.Λ := hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega)
  have hBdΛ : (I.Bd : ℤ) ≤ 2 ^ I.Λ := hΛz _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega)
  have hDΛ : |I.D| ≤ 2 ^ I.Λ := H.D_le.trans hBdΛ
  have hEwΛ : I.Ew ≤ 2 ^ I.Λ := hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega)
  refine
    { pre := preOK_of H.hn H.hdn H.hE H.hA H.hu ((show coinκ I.c₀ I.n I.j' ≤ I.κ by unfold FpIn.κ; omega).trans hκκ)
        (hκs (I.p + I.p₀ * I.m + I.c₁ + I.p₀) (by unfold FpIn.κ; omega))
        (by omega)
      hu := H.ub_le
      hLq := H.beta.hLq
      hN1 := H.beta.hN1
      hBw := hκ I.Ew (by unfold FpIn.Λ; omega)
      hmO := hκs _ (by unfold FpIn.κ; omega)
      hmL := by omega
      hPO := hκs _ (by unfold FpIn.κ; omega)
      hw := H.w_le
      hbW := H.bW_le
      hb1 := I.bW_pos
      hBa := hκs _ (by unfold FpIn.κ; omega)
      hmmL := by omega
      ni := ⟨fun j _ k _ => I.a_le j k, hκs _ (by unfold FpIn.κ; omega), by omega⟩
      bo := ⟨by omega, ?_, ?_, I.lead_pos H.hm H.ht H.hC H.hL, ?_, by omega⟩
      mom := ⟨by omega, hℓ3, hr, fun j _ k _ => I.a_le j k, fun j hj k hk => H.Ad_le j k hj hk, H.D_le, I.Bd_pos,
        by unfold FpIn.Kf; omega, hKμ, hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega), by show _ ≤ I.Λ; unfold FpIn.Λ; omega,
        hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega), hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega), hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega),
        by show _ ≤ I.Λ; unfold FpIn.Λ; omega, hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega), by omega,
        by omega, (show twoPow (I.r₀ * I.ℓ₀) ≤ L by omega),
        by omega, by omega⟩
      momO := ⟨hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega),
        hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega),
        hO _ (by unfold FpIn.WAs; omega), ?_⟩
      cum := ⟨by unfold FpIn.Kf; omega, hKμ, hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega), by omega,
        fun s hs => (H.mu_le s hs).trans (hΛz _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega)),
        fun r hr => (H.kap_le r hr).trans (hΛz _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega)), hDΛ⟩
      cumO := ⟨hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega),
        hO _ (by unfold FpIn.WAs; omega)⟩
      hμC1 := hμ1
      hμ1 := hμ1
      hKμ := hKμ
      hp0 := hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega)
      hp0O := hO _ (by unfold FpIn.WAs; omega)
      expo := ⟨H.DE_pos, hμ1, hKμ, by unfold FpIn.Kf; omega, abs_le_two_pow_of_size_le (by show _ ≤ I.Λ; unfold FpIn.Λ; omega), ?_,
        hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega), hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega),
        hΛ I.eF (by unfold FpIn.Λ; omega)⟩
      expoO := ⟨hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega),
        hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega), hκs _ (by unfold FpIn.κ; omega)⟩
      pi := ⟨by omega, hμ1, hKμ, by unfold FpIn.Kf; omega, by unfold FpIn.Kf; omega, hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega),
        hDΛ, abs_le_two_pow_of_size_le (by show _ ≤ I.Λ; unfold FpIn.Λ; omega), hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega)⟩
      piO := ⟨hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega),
        hO _ (by unfold FpIn.WAs; omega)⟩
      mt := ⟨hμ1, hKμ, by unfold FpIn.Kf; omega, by omega, H.bW_le.trans hEwΛ,
        fun j hj => (H.w_le j hj).trans hEwΛ, fun j _ => (H.y_le j).trans (by unfold FpIn.Kf; omega)⟩
      mtO := ⟨hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega)⟩
      hbc := hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega)
      hbcO := hO _ (by unfold FpIn.WAs; omega)
      fin := ⟨hμ1, hKμ, by unfold FpIn.Kf; omega, ⟨hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega), hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega)⟩,
        ⟨hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega), hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega)⟩,
        ⟨hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega), hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega)⟩, ?_,
        ⟨hμ1, hKμ, by unfold FpIn.Kf; omega, I.S_lt H.hm H.ht H.hC H.hL (I.Vnum_pos H.hm H.ht H.hC H.hL).le,
          hΛ I.S (by unfold FpIn.Λ; omega), hΛ _ (by show _ ≤ I.Λ; unfold FpIn.Λ; omega)⟩⟩
      finO := ⟨hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega),
        ⟨hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega), hO _ (by unfold FpIn.WAs; omega),
          hO _ (by unfold FpIn.WAs; omega)⟩⟩
      hVn := (I.Vnum_pos H.hm H.ht H.hC H.hL).le }
  · -- `1 ≤ Bn`
    unfold FpIn.Bn
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by positivity))
  · -- the Laplacian's entries
    intro j k
    obtain ⟨h0, h1⟩ := I.Nm_bounds (by omega) j k
    rw [abs_of_nonneg h0]; unfold FpIn.Bn; push_cast; exact h1
  · -- the bordering's offset
    have h := lt_two_pow_of_size_le (x := 4 * I.m ^ 2 * (I.m * (2 ^ I.Pp * 2 ^ I.Pp)) ^ 2 *
      (I.m.factorial * (I.m * (2 ^ I.Pp * 2 ^ I.Pp)) ^ I.m) ^ 2 + 4) (e := I.κ) (by unfold FpIn.κ; omega)
    unfold FpIn.Bn
    exact_mod_cast h.trans_le (Nat.pow_le_pow_right (by norm_num) hκκ)
  · -- the moments' sum offset
    show (2 : ℤ) ^ I.Λ * 2 ^ (I.Λ * (termE I.ℓ₀).W I.Kf) < ((2 ^ κ' : ℕ) : ℤ)
    rw [← pow_add, show I.Λ + I.Λ * (termE I.ℓ₀).W I.Kf = I.Λ * ((termE I.ℓ₀).W I.Kf + 1) by ring]
    exact hO _ (by unfold FpIn.WAs; omega)
  · -- `DE ≤ 2^Λ`
    have h := hΛz I.DE.toNat (by show _ ≤ I.Λ; unfold FpIn.Λ; omega)
    rwa [Int.toNat_of_nonneg H.DE_pos.le] at h
  · -- `4 ≤ 2^Λ`
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ I.Λ := Nat.pow_le_pow_right (by norm_num) (by show _ ≤ I.Λ; unfold FpIn.Λ; omega)

/-- **The size hypotheses of the `F_p` program hold** at the offset `2^κ`. -/
theorem fpOK {C : ℝ} (H : I.Inp C) : FpOK I (2 ^ I.κ) I.La I.Kf I.μs (2 ^ I.P.W) I.Ew I.Bd I.Bn :=
  I.fpOK_ge H le_rfl le_rfl

end FpIn

end HL

end RM

end RegularSampling
