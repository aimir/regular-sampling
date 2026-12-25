/-
  Certified numerics on the machine: safety and operation counts of the coin value `cbVal` (`HLCB`).

  With weights below `E = expB Q Z N` (the iterates below `Z`) and at most `M` candidates, every elementary symmetric
  polynomial in the run is below `2^M E^M` (`esymm_le_nat`), and the denominator of the final rounding is positive
  (`esymm_pos_nat`). Every value is below `cbV j E M = 2^{j+3} E · 2^M E^M`.
-/
import RegularSampling.Machine.RM.HLCB
import RegularSampling.Machine.RM.HLBetaSafe

namespace RegularSampling

namespace RM

namespace HL

open Num

/-! ### Elementary symmetric polynomials of naturals -/

theorem esymm_zero_nat {ι : Type*} (x : ι → ℕ) (s : Multiset ι) : (s.map x).esymm 0 = 1 := by
  simp [Multiset.esymm, Multiset.powersetCard_zero_left]

theorem esymm_le_nat {ι : Type*} (x : ι → ℕ) (B : ℕ) (hB : 1 ≤ B) (hx : ∀ i, x i ≤ B) :
    ∀ (l : List ι) (k : ℕ), ((l : Multiset ι).map x).esymm k ≤ 2 ^ l.length * B ^ l.length
  | [], k => by
    rcases k with _ | k
    · simp [esymm_zero_nat]
    · simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | a :: l, k => by
    rcases k with _ | k
    · rw [esymm_zero_nat]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
    · rw [← Multiset.cons_coe, Multiset.map_cons, esymm_cons]
      have h1 := esymm_le_nat x B hB hx l (k + 1)
      have h2 := esymm_le_nat x B hB hx l k
      have hxa := hx a
      set U := 2 ^ l.length * B ^ l.length
      have : x a * ((l : Multiset ι).map x).esymm k ≤ B * U := Nat.mul_le_mul hxa h2
      calc ((l : Multiset ι).map x).esymm (k + 1) + x a * ((l : Multiset ι).map x).esymm k ≤ U + B * U := by omega
        _ ≤ 2 ^ (a :: l).length * B ^ (a :: l).length := by
          simp only [List.length_cons, pow_succ, U]
          nlinarith [Nat.zero_le (2 ^ l.length * B ^ l.length)]

theorem esymm_pos_nat {ι : Type*} (x : ι → ℕ) (hx : ∀ i, 1 ≤ x i) :
    ∀ (l : List ι) (k : ℕ), k ≤ l.length → 1 ≤ ((l : Multiset ι).map x).esymm k
  | [], k, hk => by
    obtain rfl : k = 0 := by simpa using hk
    rw [esymm_zero_nat]
  | a :: l, k, hk => by
    rcases k with _ | k
    · rw [esymm_zero_nat]
    · rw [← Multiset.cons_coe, Multiset.map_cons, esymm_cons]
      have h2 := esymm_pos_nat x hx l k (by simp at hk; omega)
      have : 1 ≤ x a * ((l : Multiset ι).map x).esymm k := Nat.one_le_iff_ne_zero.2
        (Nat.mul_ne_zero (by have := hx a; omega) (by omega))
      omega

theorem esymm_mono_len {ι : Type*} (x : ι → ℕ) (B : ℕ) (hB : 1 ≤ B) (hx : ∀ i, x i ≤ B) (l : List ι) (M : ℕ)
    (hM : l.length ≤ M) (k : ℕ) : ((l : Multiset ι).map x).esymm k ≤ 2 ^ M * B ^ M :=
  (esymm_le_nat x B hB hx l k).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hM)
    (Nat.pow_le_pow_right hB hM))

/-! ### Bounds of the coin value -/

/-- The value bound of `cbVal`. -/
def cbV (j E M : ℕ) : ℕ := 2 ^ (j + 3) * E * (2 ^ M * E ^ M)

/-- Side conditions of `cbVal`. -/
structure CbOK (Q N Z j M O L m : ℕ) : Prop where
  hN1 : 1 ≤ N
  hmL : m ≤ L
  hML : M < L
  hO : cbV j (expB Q Z N) M < O

namespace CbOK

variable {Q N Z j M O L m : ℕ} (B : CbOK Q N Z j M O L m)
include B

theorem E1 : 1 ≤ expB Q Z N := (Nat.le_add_left 1 _).trans (le_expB Q Z N B.hN1)

theorem EB1 : 1 ≤ 2 ^ M * expB Q Z N ^ M :=
  Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (by have := B.E1; positivity))

theorem EB_le : 2 ^ (j + 3) * (expB Q Z N * (2 ^ M * expB Q Z N ^ M)) ≤ cbV j (expB Q Z N) M := by
  unfold cbV; rw [mul_assoc]

theorem E_lt : expB Q Z N < O := by
  have h1 := B.E1; have h2 := B.EB1; have h3 := B.hO
  unfold cbV at h3
  have : expB Q Z N ≤ 2 ^ (j + 3) * expB Q Z N * (2 ^ M * expB Q Z N ^ M) := by
    calc expB Q Z N = 1 * expB Q Z N * 1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ Nat.one_le_two_pow) h2
  omega

theorem M_lt : M + 1 < O := by
  have h1 := B.E1; have h2 := B.EB1; have h3 := B.hO
  unfold cbV at h3
  have hM : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
  have h4 : 2 ≤ 2 ^ (j + 3) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 2 ^ (M + 1) ≤ 2 ^ (j + 3) * expB Q Z N * (2 ^ M * expB Q Z N ^ M) := by
    calc 2 ^ (M + 1) = 2 * 2 ^ M := by ring
      _ ≤ 2 ^ (j + 3) * 2 ^ M := Nat.mul_le_mul_right _ h4
      _ = 2 ^ (j + 3) * 1 * (2 ^ M * 1) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ B.E1) (Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ B.E1))
  omega

theorem O1 : 1 ≤ O := by have := B.M_lt; omega

theorem O2 : 2 ≤ O := by have := B.M_lt; omega

end CbOK

/-! ### Initialization -/

theorem initE_safe {Q N Z j M O L m : ℕ} (B : CbOK Q N Z j M O L m) {J : ℕ} {uu : Fin m → ℕ}
    {cl : List (Fin m)} {t k : ℕ} (hkM : k ≤ M) (τ : St 40 6) (hg : Good O L τ) (h : CbIn Q N J uu cl t k τ) :
    initE.Safe O L τ := by
  have hO1 := B.O1
  have hO2 := B.O2
  have hM := B.M_lt
  have hML := B.hML
  refine safe_seqG hO1 hg (safe_opG hg 32 .add trivial (Arg.ok_c (by simp; omega)) ?_
    (fun h => absurd h not_divmod_add)) fun hg1 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, h.hk]
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt (by omega)
  set τ1 := (HS.op 32 .add (.v 26) (.c 1) : HS 40 6).exec τ with hτ1
  have t32 : τ1.s 32 = ((k + 1 : ℕ) : ℤ) := by simp [τ1, setS, Op.f, h.hk]
  have hN : ((Arg.v 32 : Arg 40).eval (setS τ1 30 0).s).toNat = k + 1 := by
    simp [setS, Function.update_apply, t32]
  refine safe_seqG hO1 hg1 (safe_loopG hO1 30 (.v 32) (.put 4 (.v 30) (.c 0)) τ1 hg1 (fun r τ' => τ'.s 30 = r)
    (by simp) (fun r τ' _ hτ => by simp [HS.body, setS, setA, hτ]) ?_ (fun r τ' hr hτ hgτ => ?_)) fun hg2 => ?_
  · simp only [Arg.eval_v, setS, Function.update_apply, show (32 : Fin 40) ≠ 30 by decide, if_false]
    rw [t32]; exact abs_natCast_lt (by omega)
  · rw [hN] at hr
    refine ⟨safe_putG hgτ 4 trivial (Arg.ok_c (by simp; omega)) (by simp [hτ]) (by simp [hτ]; omega), ?_⟩
    simp only [exec_put, setA_s, hτ]
    rw [show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt (by omega)
  · exact safe_putG hg2 4 (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega)) (by simp) (by simp; omega)

theorem initE_steps (L k : ℕ) {Q N J m : ℕ} {uu : Fin m → ℕ} {cl : List (Fin m)} {t : ℕ} (τ : St 40 6)
    (h : CbIn Q N J uu cl t k τ) : initE.steps L τ ≤ 280 + 12 * L + (k + 1) * (172 + 12 * L) := by
  set τ1 := (HS.op 32 .add (.v 26) (.c 1) : HS 40 6).exec τ with hτ1
  have t32 : τ1.s 32 = ((k + 1 : ℕ) : ℤ) := by simp [τ1, setS, Op.f, h.hk]
  have hN : ((Arg.v 32 : Arg 40).eval (setS τ1 30 0).s).toNat = k + 1 := by
    simp [setS, Function.update_apply, t32]
  have s := steps_loop_le L 30 (.v 32) (.put 4 (.v 30) (.c 0)) τ1 (fun _ _ => True) trivial
    (fun _ _ _ _ => trivial) (160 + 12 * L) (fun k τ _ _ => by simp [HS.steps])
  rw [hN, show 160 + 12 * L + 12 = 172 + 12 * L by ring] at s
  show 80 + (HS.steps L (HS.loop 30 (.v 32) (.put 4 (.v 30) (.c 0))) τ1 + (160 + 12 * L)) ≤ _
  omega

/-! ### The inner DP loop -/

theorem dpInner_safe {O L E EB : ℕ} (hO1 : 1 ≤ O) (k w : ℕ) (e : ℕ → ℕ) (hw : w ≤ E) (he : ∀ r ≤ k, e r ≤ EB)
    (hd : ∀ r ≤ k, dpStep w e k r ≤ EB) (hV : E * EB < O) (hEB : EB ≤ E * EB) (hkO : k < O) (hkL : k < L)
    (τ : St 40 6) (hg : Good O L τ) (h26 : τ.s 26 = k) (h31 : τ.s 31 = w) (hA : ∀ r ≤ k, τ.A 4 r = e r) :
    dpInner.Safe O L τ := by
  have hN : ((Arg.v 26 : Arg 40).eval (setS τ 29 0).s).toNat = k := by
    simp [setS, Function.update_apply, h26]
  have h0 : DpInv k w e 0 (setS τ 29 0) := by
    refine ⟨by simp [setS, Function.update_apply, h26], by simp [setS, Function.update_apply, h31], by simp,
      fun r hr => ?_⟩
    rw [if_neg (by omega)]; exact hA r hr
  unfold dpInner
  refine safe_loopG hO1 29 (.v 26) _ τ hg (DpInv k w e) h0 (fun r' σ hr' hσ => by
    rw [hN] at hr'; exact dpInner_body k w e r' hr' σ hσ) ?_ (fun r' τ' hr' hτ hgτ => ?_)
  · simp only [Arg.eval_v, setS, Function.update_apply, show (26 : Fin 40) ≠ 29 by decide, if_false, h26]
    exact abs_natCast_lt hkO
  rw [hN] at hr'
  obtain ⟨g26, g31, g29, gA⟩ := hτ
  set r := k - r' with hr
  have hr1 : 1 ≤ r := by omega
  have hrk : r ≤ k := by omega
  have er : τ'.A 4 r = e r := by rw [gA r hrk, if_neg (by omega)]
  have er1 : τ'.A 4 (r - 1) = e (r - 1) := by rw [gA (r - 1) (by omega), if_neg (by omega)]
  have hdr : dpStep w e k r = e r + w * e (r - 1) := by unfold dpStep; rw [if_pos ⟨hr1, hrk⟩]
  have hdle := hd r hrk
  have hw1 : w * e (r - 1) ≤ E * EB := Nat.mul_le_mul hw (he (r - 1) (by omega))
  refine ⟨?_, ?_⟩
  swap
  · rw [exec_s_frame 29 _ τ' (by decide), g29]
    rw [show ((r' : ℤ) + 1) = ((r' + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt (by omega)
  refine safe_seqG hO1 hgτ (safe_opG hgτ 30 .sub trivial trivial ?_ (fun h => absurd h not_divmod_sub))
    fun g1 => ?_
  · simp only [Arg.eval_v, Op.f, g26, g29]
    rw [show ((k : ℤ) - r') = ((k - r' : ℕ) : ℤ) by omega]
    exact abs_natCast_lt (by omega)
  set τ1 := (HS.op 30 .sub (.v 26) (.v 29) : HS 40 6).exec τ' with hτ1
  have t30 : τ1.s 30 = r := by simp [τ1, setS, Op.f, g26, g29]; omega
  refine safe_seqG hO1 g1 (safe_getG g1 33 4 trivial (by simp [t30]) (by simp [t30]; omega)) fun g2 => ?_
  set τ2 := (HS.get 33 4 (.v 30) : HS 40 6).exec τ1 with hτ2
  have u33 : τ2.s 33 = e r := by
    simp only [τ2, exec_get, setS_s_self, Arg.eval_v, t30, Int.toNat_natCast]; exact er
  have u30 : τ2.s 30 = r := by simp [τ2, setS, Function.update_apply, t30]
  refine safe_seqG hO1 g2 (safe_opG g2 38 .sub trivial (Arg.ok_c (by simp; omega)) ?_
    (fun h => absurd h not_divmod_sub)) fun g3 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, u30]
    rw [show ((r : ℤ) - 1) = ((r - 1 : ℕ) : ℤ) by omega]
    exact abs_natCast_lt (by omega)
  set τ3 := (HS.op 38 .sub (.v 30) (.c 1) : HS 40 6).exec τ2 with hτ3
  have v38 : τ3.s 38 = ((r - 1 : ℕ) : ℤ) := by simp [τ3, setS, Op.f, u30]; omega
  refine safe_seqG hO1 g3 (safe_getG g3 39 4 trivial (by simp [v38]) (by simp [v38]; omega)) fun g4 => ?_
  set τ4 := (HS.get 39 4 (.v 38) : HS 40 6).exec τ3 with hτ4
  have w39 : τ4.s 39 = e (r - 1) := by
    simp only [τ4, exec_get, setS_s_self, Arg.eval_v, v38, Int.toNat_natCast]; exact er1
  have w31 : τ4.s 31 = w := by simp [τ4, τ3, τ2, τ1, setS, Function.update_apply, g31]
  have w33 : τ4.s 33 = e r := by simp [τ4, τ3, setS, Function.update_apply, u33]
  have w30 : τ4.s 30 = r := by simp [τ4, τ3, setS, Function.update_apply, u30]
  refine safe_seqG hO1 g4 (safe_opG g4 39 .mul trivial trivial ?_ (fun h => absurd h not_divmod_mul))
    fun g5 => ?_
  · simp only [Arg.eval_v, Op.f, w31, w39]
    rw [← Nat.cast_mul]; exact abs_natCast_lt (by omega)
  set τ5 := (HS.op 39 .mul (.v 31) (.v 39) : HS 40 6).exec τ4 with hτ5
  have x39 : τ5.s 39 = ((w * e (r - 1) : ℕ) : ℤ) := by simp [τ5, setS, Op.f, w31, w39]
  have x33 : τ5.s 33 = e r := by simp [τ5, setS, Function.update_apply, w33]
  have x30 : τ5.s 30 = r := by simp [τ5, setS, Function.update_apply, w30]
  refine safe_seqG hO1 g5 (safe_opG g5 33 .add trivial trivial ?_ (fun h => absurd h not_divmod_add))
    fun g6 => ?_
  · simp only [Arg.eval_v, Op.f, x33, x39]
    rw [← Nat.cast_add]; exact abs_natCast_lt (by omega)
  set τ6 := (HS.op 33 .add (.v 33) (.v 39) : HS 40 6).exec τ5 with hτ6
  have y30 : τ6.s 30 = r := by simp [τ6, setS, Function.update_apply, x30]
  exact safe_putG g6 4 trivial trivial (by simp [y30]) (by simp [y30]; omega)

/-- The body of the inner DP loop. -/
def dpBody : HS 40 6 :=
  .seq (.op 30 .sub (.v 26) (.v 29))
    (.seq (.get 33 4 (.v 30))
      (.seq (.op 38 .sub (.v 30) (.c 1))
        (.seq (.get 39 4 (.v 38))
          (.seq (.op 39 .mul (.v 31) (.v 39))
            (.seq (.op 33 .add (.v 33) (.v 39)) (.put 4 (.v 30) (.v 33)))))))

theorem dpInner_eq : dpInner = .loop 29 (.v 26) dpBody := rfl

theorem dpInner_steps (L : ℕ) (τ : St 40 6) (k : ℕ) (h26 : τ.s 26 = k) :
    dpInner.steps L τ ≤ 20 + k * (692 + 36 * L) := by
  have hN : ((Arg.v 26 : Arg 40).eval (setS τ 29 0).s).toNat = k := by
    simp [setS, Function.update_apply, h26]
  rw [dpInner_eq]
  have s := steps_loop_le L 29 (.v 26) dpBody τ (fun _ _ => True) trivial (fun _ _ _ _ => trivial) (680 + 36 * L)
    (fun _ _ _ _ => by simp [dpBody, HS.steps]; omega)
  rw [hN, show 680 + 36 * L + 12 = 692 + 36 * L by ring] at s
  exact s


/-! ### The outer DP loop -/

theorem expC_safe {O L Q z N : ℕ} (σ : St 40 6) (h19 : σ.s 19 = z) (h1 : σ.s 1 = 2 ^ Q) (h2 : σ.s 2 = N)
    (hB : expB Q z N < O) : expC.Safe O L σ := by
  unfold expC
  rw [safe_rename fC_inj gC_inj]
  exact expP_safe Q z N O L _ h19 h1 h2 hB

theorem expC_steps (L N : ℕ) (σ : St 40 6) (h2 : σ.s 2 = N) : expC.steps L σ ≤ 180 + N * 412 := by
  unfold expC
  rw [steps_rename fC_inj gC_inj]
  exact expP_steps' L N _ h2

theorem wX_le {Q N Z m : ℕ} (uu : Fin m → ℕ) (hZ : ∀ i, uu i ≤ Z) (i : Fin m) : wX Q N uu i ≤ expB Q Z N :=
  (expFix_le_expB _ _ _).trans (expB_mono (hZ i))

theorem outerBody_safe {Q N Z j M O L m : ℕ} (B : CbOK Q N Z j M O L m) {J : ℕ} (uu : Fin m → ℕ)
    (hZ : ∀ i, uu i ≤ Z) (cl : List (Fin m)) (hcM : cl.length ≤ M) (t k : ℕ) (hkM : k ≤ M) (q : ℕ)
    (hq : q < cl.length - (t + 1)) (τ : St 40 6) (hg : Good O L τ) (h : OutInv Q N J uu cl t k q τ) :
    outerBody.Safe O L τ ∧ |(outerBody.exec τ).s 28 + 1| < O := by
  have hO1 := B.O1
  have hM := B.M_lt
  have hML := B.hML
  have hmL := B.hmL
  have hE := B.E_lt
  have hE1 := B.E1
  have hEB1 := B.EB1
  have hcb := B.hO
  have hEBO : expB Q Z N * (2 ^ M * expB Q Z N ^ M) < O := by
    have := B.EB_le
    have : expB Q Z N * (2 ^ M * expB Q Z N ^ M) ≤ 2 ^ (j + 3) * (expB Q Z N * (2 ^ M * expB Q Z N ^ M)) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have hEBle : 2 ^ M * expB Q Z N ^ M ≤ expB Q Z N * (2 ^ M * expB Q Z N ^ M) := Nat.le_mul_of_pos_left _ hE1
  have hZE : Z < expB Q Z N := le_expB Q Z N B.hN1
  obtain ⟨hin, h28, hA4⟩ := h
  set pos := t + 1 + q with hpos
  have hposl : pos < cl.length := by omega
  set i : Fin m := cl[pos] with hi
  refine ⟨?_, ?_⟩
  swap
  · rw [exec_s_frame 28 outerBody τ (by decide), h28]
    rw [show ((q : ℤ) + 1) = ((q + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt (by omega)
  unfold outerBody
  refine safe_seqG hO1 hg (safe_opG hg 33 .add trivial (Arg.ok_c (by simp; omega)) ?_
    (fun h => absurd h not_divmod_add)) fun g1 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, hin.ht]
    rw [show ((t : ℤ) + 1) = ((t + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt (by omega)
  set τ1 := (HS.op 33 .add (.v 25) (.c 1) : HS 40 6).exec τ with hτ1
  have t33 : τ1.s 33 = ((t + 1 : ℕ) : ℤ) := by simp [τ1, setS, Op.f, hin.ht]
  have t28 : τ1.s 28 = q := by simp [τ1, setS, Function.update_apply, h28]
  refine safe_seqG hO1 g1 (safe_opG g1 33 .add trivial trivial ?_ (fun h => absurd h not_divmod_add))
    fun g2 => ?_
  · simp only [Arg.eval_v, Op.f, t33, t28]
    rw [← Nat.cast_add]
    exact abs_natCast_lt (by omega)
  set τ2 := (HS.op 33 .add (.v 33) (.v 28) : HS 40 6).exec τ1 with hτ2
  have u33 : τ2.s 33 = pos := by simp [τ2, setS, Op.f, t33, t28, hpos]
  refine safe_seqG hO1 g2 (safe_getG g2 36 3 trivial (by simp [u33]) (by simp [u33]; omega)) fun g3 => ?_
  set τ3 := (HS.get 36 3 (.v 33) : HS 40 6).exec τ2 with hτ3
  have v36 : τ3.s 36 = (i : ℕ) := by
    simp only [τ3, exec_get, setS_s_self, Arg.eval_v, u33, Int.toNat_natCast]
    exact hin.hcl pos hposl
  refine safe_seqG hO1 g3 (safe_getG g3 17 1 trivial (by simp [v36]) (by simp [v36]; omega)) fun g4 => ?_
  set τ4 := (HS.get 17 1 (.v 36) : HS 40 6).exec τ3 with hτ4
  have w17 : τ4.s 17 = uu i := by
    simp only [τ4, exec_get, setS_s_self, Arg.eval_v, v36, Int.toNat_natCast]
    exact hin.hu i i.isLt
  have hui := hZ i
  refine safe_seqG hO1 g4 (safe_opG g4 19 .add trivial (Arg.ok_c (by simp; omega)) ?_
    (fun h => absurd h not_divmod_add)) fun g5 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, w17, add_zero]
    exact abs_natCast_lt (by omega)
  set τ5 := (HS.op 19 .add (.v 17) (.c 0) : HS 40 6).exec τ4 with hτ5
  have x19 : τ5.s 19 = uu i := by simp [τ5, setS, Op.f, w17]
  have x1 : τ5.s 1 = 2 ^ Q := by simp [τ5, τ4, τ3, τ2, τ1, setS, Function.update_apply, hin.hQ]
  have x2 : τ5.s 2 = N := by simp [τ5, τ4, τ3, τ2, τ1, setS, Function.update_apply, hin.hN]
  refine safe_seqG hO1 g5 (expC_safe τ5 x19 x1 x2 ((expB_mono hui).trans_lt hE)) fun g6 => ?_
  have hEx := expC_exec Q (uu i) N τ5 x19 x1 x2
  set τ6 := expC.exec τ5 with hτ6
  have f6 : ∀ x : Fin 40, expC.wS x = false → τ6.s x = τ5.s x := fun x hx => exec_s_frame x expC τ5 hx
  have f6A : τ6.A = τ5.A := funext fun A => exec_A_frame A expC τ5 (by fin_cases A <;> decide)
  have hw : wX Q N uu i ≤ expB Q Z N := wX_le uu hZ i
  refine safe_seqG hO1 g6 (safe_opG g6 31 .add trivial (Arg.ok_c (by simp; omega)) ?_
    (fun h => absurd h not_divmod_add)) fun g7 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, hEx, add_zero]
    exact abs_natCast_lt (by unfold wX at hw; omega)
  set τ7 := (HS.op 31 .add (.v 21) (.c 0) : HS 40 6).exec τ6 with hτ7
  have y26 : τ7.s 26 = k := by
    simp only [τ7, exec_op, setS, Function.update_apply, show (26 : Fin 40) ≠ 31 by decide, if_false]
    rw [f6 26 (by decide)]; simp [τ5, τ4, τ3, τ2, τ1, setS, Function.update_apply, hin.hk]
  have y31 : τ7.s 31 = wX Q N uu i := by simp [τ7, setS, Op.f, hEx, wX]
  have yA : τ7.A = τ.A := by simp [τ7, setS, f6A, τ5, τ4, τ3, τ2, τ1]
  set pre := (cl.drop (t + 1)).take q with hpre
  have hpre_len : pre.length ≤ M := by
    simp only [pre, List.length_take, List.length_drop]; omega
  have hpre_len1 : pre.length + 1 ≤ M := by
    simp only [pre, List.length_take, List.length_drop]; omega
  refine dpInner_safe hO1 k (wX Q N uu i) (fun r => (((pre : List (Fin m)) : Multiset (Fin m)).map (wX Q N uu)).esymm r)
    hw (fun r _ => esymm_mono_len _ _ hE1 (wX_le uu hZ) pre M hpre_len r) (fun r hr => ?_) hEBO hEBle
    (by omega) (by omega) τ7 g7 y26 y31 (fun r hr => by rw [yA]; exact hA4 r hr)
  rw [dpStep_esymm (wX Q N uu) ((pre : List (Fin m)) : Multiset (Fin m)) i _ k (fun r _ => rfl) r hr,
    Multiset.cons_coe]
  exact esymm_mono_len _ _ hE1 (wX_le uu hZ) (i :: pre) M (by simp; omega) r

theorem outerBody_steps (L : ℕ) {Q N J m : ℕ} (uu : Fin m → ℕ) (cl : List (Fin m)) (t k q : ℕ) (τ : St 40 6)
    (h : OutInv Q N J uu cl t k q τ) :
    outerBody.steps L τ ≤ 740 + 24 * L + 412 * N + k * (692 + 36 * L) := by
  obtain ⟨hin, h28, hA4⟩ := h
  set τ1 := (HS.op 33 .add (.v 25) (.c 1) : HS 40 6).exec τ with hτ1
  set τ2 := (HS.op 33 .add (.v 33) (.v 28) : HS 40 6).exec τ1 with hτ2
  set τ3 := (HS.get 36 3 (.v 33) : HS 40 6).exec τ2 with hτ3
  set τ4 := (HS.get 17 1 (.v 36) : HS 40 6).exec τ3 with hτ4
  set τ5 := (HS.op 19 .add (.v 17) (.c 0) : HS 40 6).exec τ4 with hτ5
  have x2 : τ5.s 2 = N := by simp [τ5, τ4, τ3, τ2, τ1, setS, Function.update_apply, hin.hN]
  have he := expC_steps L N τ5 x2
  set τ6 := expC.exec τ5 with hτ6
  have f6 : ∀ x : Fin 40, expC.wS x = false → τ6.s x = τ5.s x := fun x hx => exec_s_frame x expC τ5 hx
  set τ7 := (HS.op 31 .add (.v 21) (.c 0) : HS 40 6).exec τ6 with hτ7
  have y26 : τ7.s 26 = k := by
    simp only [τ7, exec_op, setS, Function.update_apply, show (26 : Fin 40) ≠ 31 by decide, if_false]
    rw [f6 26 (by decide)]; simp [τ5, τ4, τ3, τ2, τ1, setS, Function.update_apply, hin.hk]
  have hd := dpInner_steps L τ7 k y26
  show 80 + (80 + ((100 + 12 * L) + ((100 + 12 * L) + (80 + (expC.steps L τ5 + (80 + dpInner.steps L τ7)))))) ≤ _
  omega


theorem dpOuter_init {Q N J m : ℕ} (uu : Fin m → ℕ) (cl : List (Fin m)) (t k : ℕ) (ht : t < cl.length)
    (τ : St 40 6) (hin : CbIn Q N J uu cl t k τ) (h4 : ∀ r ≤ k, τ.A 4 r = if r = 0 then 1 else 0) :
    OutInv Q N J uu cl t k 0 (setS ((HS.op 32 .sub (.v 32) (.c 1) : HS 40 6).exec
      ((HS.op 32 .sub (.v 24) (.v 25) : HS 40 6).exec τ)) 28 0) ∧
    ((Arg.v 32 : Arg 40).eval (setS ((HS.op 32 .sub (.v 32) (.c 1) : HS 40 6).exec
      ((HS.op 32 .sub (.v 24) (.v 25) : HS 40 6).exec τ)) 28 0).s).toNat = cl.length - (t + 1) := by
  set τ1 := (HS.op 32 .sub (.v 32) (.c 1) : HS 40 6).exec ((HS.op 32 .sub (.v 24) (.v 25) : HS 40 6).exec τ)
  have h1 : CbIn Q N J uu cl t k τ1 := hin.of_frame (fun x hx => by
    fin_cases hx <;> simp [τ1, setS, Function.update_apply]) rfl rfl
  refine ⟨⟨h1.of_frame (fun x hx => by fin_cases hx <;> simp [setS, Function.update_apply]) rfl rfl, by simp,
    fun r hr => ?_⟩, ?_⟩
  · simp only [setS_A, List.take_zero, Multiset.coe_nil, Multiset.map_zero]
    rw [show τ1.A 4 r = τ.A 4 r from rfl, h4 r hr]
    rcases r with _ | r
    · simp [Multiset.esymm, Multiset.powersetCard_zero_left]
    · simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  · simp [τ1, setS, Function.update_apply, hin.hc, hin.ht, Op.f]; omega

theorem dpOuter_safe {Q N Z j M O L m : ℕ} (B : CbOK Q N Z j M O L m) {J : ℕ} (uu : Fin m → ℕ)
    (hZ : ∀ i, uu i ≤ Z) (cl : List (Fin m)) (hcM : cl.length ≤ M) (t k : ℕ) (ht : t < cl.length) (hkM : k ≤ M)
    (τ : St 40 6) (hg : Good O L τ) (hin : CbIn Q N J uu cl t k τ)
    (h4 : ∀ r ≤ k, τ.A 4 r = if r = 0 then 1 else 0) : dpOuter.Safe O L τ := by
  have hO1 := B.O1
  have hM := B.M_lt
  refine safe_seqG hO1 hg (safe_opG hg 32 .sub trivial trivial ?_ (fun h => absurd h not_divmod_sub))
    fun g1 => ?_
  · simp only [Arg.eval_v, Op.f, hin.hc, hin.ht]
    rw [show ((cl.length : ℤ) - t) = ((cl.length - t : ℕ) : ℤ) by omega]
    exact abs_natCast_lt (by omega)
  refine safe_seqG hO1 g1 (safe_opG g1 32 .sub trivial (Arg.ok_c (by simp; omega)) ?_
    (fun h => absurd h not_divmod_sub)) fun g2 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f]
    rw [show ((HS.op 32 .sub (.v 24) (.v 25) : HS 40 6).exec τ).s 32 = ((cl.length - t : ℕ) : ℤ) by
      simp [setS, Op.f, hin.hc, hin.ht]; omega]
    rw [show (((cl.length - t : ℕ) : ℤ) - 1) = ((cl.length - t - 1 : ℕ) : ℤ) by omega]
    exact abs_natCast_lt (by omega)
  obtain ⟨h0, hN⟩ := dpOuter_init uu cl t k ht τ hin h4
  refine safe_loopG hO1 28 (.v 32) outerBody _ g2 (OutInv Q N J uu cl t k) h0
    (fun q σ hq hσ => by rw [hN] at hq; exact outerBody_exec uu cl t k q hq σ hσ) ?_
    (fun q τ' hq hτ hgτ => by rw [hN] at hq; exact outerBody_safe B uu hZ cl hcM t k hkM q hq τ' hgτ hτ)
  rw [← Int.toNat_of_nonneg (show (0 : ℤ) ≤ (Arg.v 32 : Arg 40).eval _ by
    simp [setS, Function.update_apply, Op.f, hin.hc, hin.ht]; omega), hN]
  exact abs_natCast_lt (by omega)

theorem dpOuter_steps (L : ℕ) {Q N J m : ℕ} (uu : Fin m → ℕ) (cl : List (Fin m)) (t k : ℕ) (ht : t < cl.length)
    (τ : St 40 6) (hin : CbIn Q N J uu cl t k τ) (h4 : ∀ r ≤ k, τ.A 4 r = if r = 0 then 1 else 0) :
    dpOuter.steps L τ ≤ 180 + cl.length * (752 + 24 * L + 412 * N + k * (692 + 36 * L)) := by
  obtain ⟨h0, hN⟩ := dpOuter_init uu cl t k ht τ hin h4
  have s := steps_loop_le L 28 (.v 32) outerBody _ (OutInv Q N J uu cl t k) h0
    (fun q σ hq hσ => by rw [hN] at hq; exact outerBody_exec uu cl t k q hq σ hσ) _
    (fun q τ' _ hτ => outerBody_steps L uu cl t k q τ' hτ)
  rw [hN] at s
  show 80 + (80 + HS.steps L (HS.loop 28 (.v 32) outerBody) _) ≤ _
  have : (cl.length - (t + 1)) * (740 + 24 * L + 412 * N + k * (692 + 36 * L) + 12) ≤
      cl.length * (752 + 24 * L + 412 * N + k * (692 + 36 * L)) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega


/-! ### The final block and the coin value -/

set_option maxHeartbeats 1000000 in
theorem finalB_safe {Q N Z j M O L m : ℕ} (B : CbOK Q N Z j M O L m) (uu : Fin m → ℕ)
    (hZ : ∀ i, uu i ≤ Z) (cl : List (Fin m)) (hcM : cl.length ≤ M) (t k : ℕ) (ht : t < cl.length) (hk1 : 1 ≤ k)
    (hkc : k ≤ cl.length - t) (τ : St 40 6) (hg : Good O L τ) (hin : CbIn Q N (2 ^ (j + 1)) uu cl t k τ)
    (hA : ∀ r ≤ k, τ.A 4 r = (((cl.drop (t + 1) : List (Fin m)) : Multiset (Fin m)).map (wX Q N uu)).esymm r) :
    finalB.Safe O L τ := by
  have hO1 := B.O1
  have hO2 := B.O2
  have hM := B.M_lt
  have hML := B.hML
  have hmL := B.hmL
  have hE := B.E_lt
  have hE1 := B.E1
  have hEB1 := B.EB1
  have hcb := B.hO
  have hZE : Z < expB Q Z N := le_expB Q Z N B.hN1
  set E := expB Q Z N with hEdef
  set EB := 2 ^ M * E ^ M with hEBdef
  set rest := cl.drop (t + 1) with hrest
  set a : Fin m := cl[t] with ha
  set x := wX Q N uu with hx
  have hrestl : rest.length = cl.length - (t + 1) := by simp [rest]
  set e1 := (((rest : List (Fin m)) : Multiset (Fin m)).map x).esymm (k - 1) with he1
  set e0 := (((rest : List (Fin m)) : Multiset (Fin m)).map x).esymm k with he0
  have he1B : e1 ≤ EB := esymm_mono_len _ _ hE1 (wX_le uu hZ) rest M (by omega) _
  have he0B : e0 ≤ EB := esymm_mono_len _ _ hE1 (wX_le uu hZ) rest M (by omega) _
  have he1p : 1 ≤ e1 := esymm_pos_nat x (fun i => one_le_expFix _ _ _ B.hN1) rest (k - 1) (by omega)
  have hxa : x a ≤ E := wX_le uu hZ a
  have hxa1 : 1 ≤ x a := one_le_expFix _ _ _ B.hN1
  have hNm : x a * e1 ≤ E * EB := Nat.mul_le_mul hxa he1B
  have hNm1 : 1 ≤ x a * e1 := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have hEB_E : EB ≤ E * EB := Nat.le_mul_of_pos_left _ hE1
  have hj : 4 ≤ 2 ^ (j + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcbV : 2 ^ (j + 3) * (E * EB) < O := B.EB_le.trans_lt hcb
  have hJ : 2 ^ (j + 3) = 2 * 2 ^ (j + 2) := by rw [pow_succ]; ring
  have hJ' : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by rw [pow_succ]; ring
  have hX : 2 ^ (j + 1) * (x a * e1) + (e0 + x a * e1) ≤ 2 ^ (j + 2) * (E * EB) := by
    have h1 : 2 ^ (j + 1) * (x a * e1) ≤ 2 ^ (j + 1) * (E * EB) := Nat.mul_le_mul_left _ hNm
    have hP2 : 2 ≤ 2 ^ (j + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 * (E * EB) ≤ 2 ^ (j + 1) * (E * EB) := Nat.mul_le_mul_right _ hP2
    have h3 : 2 ^ (j + 2) * (E * EB) = 2 * (2 ^ (j + 1) * (E * EB)) := by rw [hJ']; ring
    omega
  have hXO : 2 ^ (j + 2) * (E * EB) < O := by
    have : 2 ^ (j + 2) * (E * EB) ≤ 2 ^ (j + 3) * (E * EB) := Nat.mul_le_mul_right _ (by omega)
    omega
  unfold finalB
  refine safe_seqG hO1 hg (safe_getG hg 36 3 trivial (by simp [hin.ht]) (by simp [hin.ht]; omega)) fun g1 => ?_
  set τ1 := (HS.get 36 3 (.v 25) : HS 40 6).exec τ with hτ1
  have t36 : τ1.s 36 = (a : ℕ) := by
    simp only [τ1, exec_get, setS_s_self, Arg.eval_v, hin.ht, Int.toNat_natCast]; exact hin.hcl t ht
  refine safe_seqG hO1 g1 (safe_getG g1 17 1 trivial (by simp [t36]) (by simp [t36]; omega)) fun g2 => ?_
  set τ2 := (HS.get 17 1 (.v 36) : HS 40 6).exec τ1 with hτ2
  have u17 : τ2.s 17 = uu a := by
    simp only [τ2, exec_get, setS_s_self, Arg.eval_v, t36, Int.toNat_natCast]; exact hin.hu a a.isLt
  have hua := hZ a
  refine safe_seqG hO1 g2 (safe_opG g2 19 .add trivial (Arg.ok_c (by simp; omega)) ?_
    (fun h => absurd h not_divmod_add)) fun g3 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, u17, add_zero]; exact abs_natCast_lt (by omega)
  set τ3 := (HS.op 19 .add (.v 17) (.c 0) : HS 40 6).exec τ2 with hτ3
  have v19 : τ3.s 19 = uu a := by simp [τ3, setS, Op.f, u17]
  have v1 : τ3.s 1 = 2 ^ Q := by simp [τ3, τ2, τ1, setS, Function.update_apply, hin.hQ]
  have v2 : τ3.s 2 = N := by simp [τ3, τ2, τ1, setS, Function.update_apply, hin.hN]
  refine safe_seqG hO1 g3 (expC_safe τ3 v19 v1 v2 ((expB_mono hua).trans_lt hE)) fun g4 => ?_
  have hEx := expC_exec Q (uu a) N τ3 v19 v1 v2
  set τ4 := expC.exec τ3 with hτ4
  have f4 : ∀ x : Fin 40, expC.wS x = false → τ4.s x = τ3.s x := fun x hx => exec_s_frame x expC τ3 hx
  have f4A : τ4.A = τ3.A := funext fun A => exec_A_frame A expC τ3 (by fin_cases A <;> decide)
  have w26 : τ4.s 26 = k := by rw [f4 26 (by decide)]; simp [τ3, τ2, τ1, setS, Function.update_apply, hin.hk]
  have w27 : τ4.s 27 = 2 ^ (j + 1) := by
    rw [f4 27 (by decide)]; simp [τ3, τ2, τ1, setS, Function.update_apply, hin.hJ]
  have wA : τ4.A 4 = τ.A 4 := by rw [f4A]; rfl
  refine safe_seqG hO1 g4 (safe_opG g4 31 .add trivial (Arg.ok_c (by simp; omega)) ?_
    (fun h => absurd h not_divmod_add)) fun g5 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, hEx, add_zero]
    exact abs_natCast_lt (by have := hxa; simp only [x, wX] at this; omega)
  set τ5 := (HS.op 31 .add (.v 21) (.c 0) : HS 40 6).exec τ4 with hτ5
  have x31 : τ5.s 31 = x a := by simp [τ5, setS, Op.f, hEx, x, wX]
  have x26 : τ5.s 26 = k := by simp [τ5, setS, Function.update_apply, w26]
  have x27 : τ5.s 27 = 2 ^ (j + 1) := by simp [τ5, setS, Function.update_apply, w27]
  have xA : τ5.A 4 = τ.A 4 := wA
  refine safe_seqG hO1 g5 (safe_opG g5 38 .sub trivial (Arg.ok_c (by simp; omega)) ?_
    (fun h => absurd h not_divmod_sub)) fun g6 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, x26]
    rw [show ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) by omega]; exact abs_natCast_lt (by omega)
  set τ6 := (HS.op 38 .sub (.v 26) (.c 1) : HS 40 6).exec τ5 with hτ6
  have y38 : τ6.s 38 = ((k - 1 : ℕ) : ℤ) := by simp [τ6, setS, Op.f, x26]; omega
  refine safe_seqG hO1 g6 (safe_getG g6 39 4 trivial (by simp [y38]) (by simp [y38]; omega)) fun g7 => ?_
  set τ7 := (HS.get 39 4 (.v 38) : HS 40 6).exec τ6 with hτ7
  have z39 : τ7.s 39 = e1 := by
    simp only [τ7, exec_get, setS_s_self, Arg.eval_v, y38, Int.toNat_natCast]
    rw [show τ6.A 4 = τ.A 4 from xA, hA (k - 1) (by omega)]
  have z31 : τ7.s 31 = x a := by simp [τ7, τ6, setS, Function.update_apply, x31]
  have z26 : τ7.s 26 = k := by simp [τ7, τ6, setS, Function.update_apply, x26]
  have z27 : τ7.s 27 = 2 ^ (j + 1) := by simp [τ7, τ6, setS, Function.update_apply, x27]
  refine safe_seqG hO1 g7 (safe_opG g7 34 .mul trivial trivial ?_ (fun h => absurd h not_divmod_mul))
    fun g8 => ?_
  · simp only [Arg.eval_v, Op.f, z31, z39]; rw [← Nat.cast_mul]
    exact abs_natCast_lt ((hNm.trans (Nat.le_mul_of_pos_left _ (by positivity))).trans_lt hcbV)
  set τ8 := (HS.op 34 .mul (.v 31) (.v 39) : HS 40 6).exec τ7 with hτ8
  have a34 : τ8.s 34 = ((x a * e1 : ℕ) : ℤ) := by simp [τ8, setS, Op.f, z31, z39]
  have a26 : τ8.s 26 = k := by simp [τ8, setS, Function.update_apply, z26]
  have a27 : τ8.s 27 = 2 ^ (j + 1) := by simp [τ8, setS, Function.update_apply, z27]
  refine safe_seqG hO1 g8 (safe_getG g8 33 4 trivial (by simp [a26]) (by simp [a26]; omega)) fun g9 => ?_
  set τ9 := (HS.get 33 4 (.v 26) : HS 40 6).exec τ8 with hτ9
  have b33 : τ9.s 33 = e0 := by
    simp only [τ9, exec_get, setS_s_self, Arg.eval_v, a26, Int.toNat_natCast]
    rw [show τ8.A 4 = τ.A 4 from xA, hA k le_rfl]
  have b34 : τ9.s 34 = ((x a * e1 : ℕ) : ℤ) := by simp [τ9, setS, Function.update_apply, a34]
  have b27 : τ9.s 27 = 2 ^ (j + 1) := by simp [τ9, setS, Function.update_apply, a27]
  refine safe_seqG hO1 g9 (safe_opG g9 35 .add trivial trivial ?_ (fun h => absurd h not_divmod_add))
    fun g10 => ?_
  · simp only [Arg.eval_v, Op.f, b33, b34]; rw [← Nat.cast_add]
    exact abs_natCast_lt (by omega)
  set τ10 := (HS.op 35 .add (.v 33) (.v 34) : HS 40 6).exec τ9 with hτ10
  have c35 : τ10.s 35 = ((e0 + x a * e1 : ℕ) : ℤ) := by simp [τ10, setS, Op.f, b33, b34]
  have c34 : τ10.s 34 = ((x a * e1 : ℕ) : ℤ) := by simp [τ10, setS, Function.update_apply, b34]
  have c27 : τ10.s 27 = ((2 ^ (j + 1) : ℕ) : ℤ) := by simp [τ10, setS, Function.update_apply, b27]
  refine safe_seqG hO1 g10 (safe_opG g10 37 .mul trivial trivial ?_ (fun h => absurd h not_divmod_mul))
    fun g11 => ?_
  · simp only [Arg.eval_v, Op.f, c27, c34]; rw [← Nat.cast_mul]
    exact abs_natCast_lt (by omega)
  set τ11 := (HS.op 37 .mul (.v 27) (.v 34) : HS 40 6).exec τ10 with hτ11
  have d37 : τ11.s 37 = ((2 ^ (j + 1) * (x a * e1) : ℕ) : ℤ) := by simp [τ11, setS, Op.f, c27, c34]
  have d35 : τ11.s 35 = ((e0 + x a * e1 : ℕ) : ℤ) := by simp [τ11, setS, Function.update_apply, c35]
  refine safe_seqG hO1 g11 (safe_opG g11 37 .add trivial trivial ?_ (fun h => absurd h not_divmod_add))
    fun g12 => ?_
  · simp only [Arg.eval_v, Op.f, d37, d35]; rw [← Nat.cast_add]
    exact abs_natCast_lt (by omega)
  set τ12 := (HS.op 37 .add (.v 37) (.v 35) : HS 40 6).exec τ11 with hτ12
  have e37 : τ12.s 37 = ((2 ^ (j + 1) * (x a * e1) + (e0 + x a * e1) : ℕ) : ℤ) := by
    simp [τ12, setS, Op.f, d37, d35]
  have e35 : τ12.s 35 = ((e0 + x a * e1 : ℕ) : ℤ) := by simp [τ12, setS, Function.update_apply, d35]
  refine safe_seqG hO1 g12 (safe_opG g12 38 .mul (Arg.ok_c (by simp; omega)) trivial ?_
    (fun h => absurd h not_divmod_mul)) fun g13 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, e35]
    rw [show ((2 : ℤ) * ((e0 + x a * e1 : ℕ) : ℤ)) = ((2 * (e0 + x a * e1) : ℕ) : ℤ) by push_cast; rfl]
    have h4 : 4 * (E * EB) ≤ 2 ^ (j + 3) * (E * EB) := Nat.mul_le_mul_right _ (by omega)
    exact abs_natCast_lt (by omega)
  set τ13 := (HS.op 38 .mul (.c 2) (.v 35) : HS 40 6).exec τ12 with hτ13
  have f38 : τ13.s 38 = ((2 * (e0 + x a * e1) : ℕ) : ℤ) := by simp [τ13, setS, Op.f, e35]
  have f37 : τ13.s 37 = ((2 ^ (j + 1) * (x a * e1) + (e0 + x a * e1) : ℕ) : ℤ) := by
    simp [τ13, setS, Function.update_apply, e37]
  refine safe_opG g13 37 .div trivial trivial ?_ (fun _ => ?_)
  · simp only [Arg.eval_v, Op.f, f37, f38]
    rw [← Int.natCast_div]
    exact abs_natCast_lt ((Nat.div_le_self _ _).trans_lt (by omega))
  · simp only [Arg.eval_v, f38]; exact_mod_cast (by omega : 0 < 2 * (e0 + x a * e1))

theorem finalB_steps (L N : ℕ) (τ : St 40 6) (h2 : τ.s 2 = N) : finalB.steps L τ ≤ 1500 + 48 * L + 412 * N := by
  set τ1 := (HS.get 36 3 (.v 25) : HS 40 6).exec τ with hτ1
  set τ2 := (HS.get 17 1 (.v 36) : HS 40 6).exec τ1 with hτ2
  set τ3 := (HS.op 19 .add (.v 17) (.c 0) : HS 40 6).exec τ2 with hτ3
  have v2 : τ3.s 2 = N := by simp [τ3, τ2, τ1, setS, Function.update_apply, h2]
  have he := expC_steps L N τ3 v2
  show (100 + 12 * L) + ((100 + 12 * L) + (80 + (expC.steps L τ3 + (80 + (80 + ((100 + 12 * L) + (80 +
    ((100 + 12 * L) + (80 + (80 + (80 + (80 + 80)))))))))))) ≤ _
  omega

/-- The operation count of the coin value. -/
def cbS (L N c k : ℕ) : ℕ :=
  280 + 12 * L + (k + 1) * (172 + 12 * L) + (180 + c * (752 + 24 * L + 412 * N + k * (692 + 36 * L))) +
    (1500 + 48 * L + 412 * N)

theorem cbVal_safe {Q N Z j M O L m : ℕ} (B : CbOK Q N Z j M O L m) (uu : Fin m → ℕ)
    (hZ : ∀ i, uu i ≤ Z) (cl : List (Fin m)) (hcM : cl.length ≤ M) (t k : ℕ) (ht : t < cl.length) (hk1 : 1 ≤ k)
    (hkc : k ≤ cl.length - t) (τ : St 40 6) (hg : Good O L τ) (hin : CbIn Q N (2 ^ (j + 1)) uu cl t k τ) :
    cbVal.Safe O L τ := by
  have hO1 := B.O1
  have hkM : k ≤ M := by omega
  refine safe_seqG hO1 hg (initE_safe B hkM τ hg hin) fun g1 => ?_
  obtain ⟨hin1, hA1⟩ := initE_exec τ hin
  refine safe_seqG hO1 g1 (dpOuter_safe B uu hZ cl hcM t k ht hkM _ g1 hin1 hA1) fun g2 => ?_
  obtain ⟨hin2, hA2⟩ := dpOuter_exec uu cl t k ht _ hin1 hA1
  exact finalB_safe B uu hZ cl hcM t k ht hk1 hkc _ g2 hin2 hA2

theorem cbVal_steps (L : ℕ) {Q N J m : ℕ} (uu : Fin m → ℕ) (cl : List (Fin m)) (t k : ℕ) (ht : t < cl.length)
    (τ : St 40 6) (hin : CbIn Q N J uu cl t k τ) : cbVal.steps L τ ≤ cbS L N cl.length k := by
  have s1 := initE_steps L k τ hin
  obtain ⟨hin1, hA1⟩ := initE_exec τ hin
  have s2 := dpOuter_steps L uu cl t k ht _ hin1 hA1
  have s3 := finalB_steps L N _ (dpOuter_exec uu cl t k ht _ hin1 hA1).1.hN
  show initE.steps L τ + (dpOuter.steps L (initE.exec τ) + finalB.steps L (dpOuter.exec (initE.exec τ))) ≤ _
  unfold cbS
  omega

/-- **The coin value as a triple.** -/
theorem cbVal_HT {Q N Z j M O L m : ℕ} (B : CbOK Q N Z j M O L m) (uu : Fin m → ℕ)
    (hZ : ∀ i, uu i ≤ Z) (cl : List (Fin m)) (hcM : cl.length ≤ M) (t k : ℕ) (ht : t < cl.length) (hk1 : 1 ≤ k)
    (hkc : k ≤ cl.length - t) :
    HT O L (CbIn Q N (2 ^ (j + 1)) uu cl t k) cbVal
      (fun σ' => σ'.s 37 = cbA (wX Q N uu) cl[t] (cl.drop (t + 1)) k j) (cbS L N cl.length k) :=
  HT.of (fun σ hg h => cbVal_safe B uu hZ cl hcM t k ht hk1 hkc σ hg h)
    (fun σ h => cbVal_exec j uu cl t k ht hk1 σ h) (fun σ h => cbVal_steps L uu cl t k ht σ h)


end HL

end RM

end RegularSampling
