/-
  M5, random LOOP components: Huber's linear Bernoulli factory.

  `huberLoop` runs the phase step (`phaseStep`) while the phase flag is set. `huberLoop_impl`: from any phase
  state with `C ≥ 2`, `ε > 0`, `k > 0` (preserved by every phase), the loop implements `Rand.iter s (phaseBody base)`,
  by the invariant loop theorem `RS.impl_loop_inv`. The loop's own tests are paid by the walk's first geometric draw,
  which is inflated by the size of the phase state.
-/
import RegularSampling.Machine.RM.RSHuberPhaseCost
import RegularSampling.Machine.RM.NLoopInv

namespace RegularSampling
namespace RM
open scoped ENNReal
open RegularSampling.Rand
noncomputable section
namespace Comp

variable {ab : ℕ}

/-- The phase loop of Huber's factory: run phases while the flag `vP 2` is set. -/
def huberLoop (baseRS : RS ab) (o : Fin ab) : RS (22 + PR + ab) :=
  .loop (.var (Fin.castAdd ab (vP 2))) (phaseStep baseRS o)

/-- The constant of the phase loop. -/
def KHL (Kb : ℝ≥0∞) (cb k b m : ℕ) : ℝ≥0∞ :=
  3 * (KPhase Kb cb k b m + ((5 * 3 ^ 53 * KR k (max b m) : ℕ) : ℝ≥0∞) + ((5 * opc k (max (max b m) 2) : ℕ) : ℝ≥0∞))

/-- The invariant of the phase states. -/
def HInv (s : HuberState) : Prop := 2 ≤ s.C ∧ 0 < s.ε ∧ 0 < s.k

theorem HInv.next {s : HuberState} (hs : HInv s) (j : ℕ) : HInv (s.next j) := by
  obtain ⟨h1, h2, h3⟩ := hs
  refine ⟨?_, ?_, ?_⟩ <;> simp only [HuberState.next]
  · nlinarith
  · linarith
  · linarith

theorem HInv.pres (base : Rand Bool) {s s' : HuberState} (hs : HInv s)
    (hD : (phaseBody base s).dist (.inl s') ≠ 0) : HInv s' := by
  classical
  by_contra hg
  refine hD ?_
  rw [dist_eq_tsum_ind, phaseBody_expect]
  refine ENNReal.tsum_eq_zero.2 fun o => ?_
  cases o with
  | none => simp [phaseVal]
  | some j =>
    have : s.next j ≠ s' := fun h => hg (h ▸ hs.next j)
    simp [phaseVal, this]

/-- The phase's cost pays for the size of its state: the walk's first geometric draw is inflated by it. -/
theorem phaseBody_cost_ge (base : Rand Bool) (hmass : base.mass = 1) (s : HuberState) {e : ℕ} (he' : 160 ≤ e) :
    (((s.size + Nat.log2 (max s.i ⌈s.k⌉₊) + 1) ^ 53 : ℕ) : ℝ≥0∞) ≤ (phaseBody base s).cost e := by
  have h1 := walk_Y_ge (s.size + Nat.log2 (max s.i ⌈s.k⌉₊)) s.C he'
  have h3 := walkBody_cost_eq e base hmass s.C s.k s.size s.i
  have h4 := cost_iter_ge e s.i (walkBody base s.C s.k s.size)
  refine h1.trans (le_trans ?_ (le_trans h4 ?_))
  · rw [h3]; exact le_add_self
  · rw [phaseBody_cost]; exact le_self_add

/-- The sizes of the phase encoding's registers. -/
theorem size_phReg_le (s : HuberState) : ∀ j, Nat.size (reg (hw (s.C.num.toNat - s.C.den) s.C.num.toNat
    s.C.num.toNat s.C.den s.k.num.toNat s.k.den 0 s.i 0 0 1 0 0) (p4 s.ε.num.toNat s.ε.den 1 0) (q11 0 0 0 0)
    (g3 0 0) (p4 0 0 0 0) j) ≤ s.size + Nat.log2 (max s.i ⌈s.k⌉₊) + 1 := by
  have := size_num_le s.C; have := size_den_le s.C; have := size_num_le s.ε; have := size_den_le s.ε
  have := size_num_le s.k; have := size_den_le s.k
  have hL : bitSize s.C + bitSize s.ε + bitSize s.k = s.size := rfl
  have hsub : Nat.size (s.C.num.toNat - s.C.den) ≤ Nat.size s.C.num.toNat := Nat.size_le_size (Nat.sub_le _ _)
  have hi : Nat.size s.i ≤ Nat.log2 (max s.i ⌈s.k⌉₊) + 1 :=
    (size_le_log2_succ s.i).trans (by have := log2_mono (le_max_left s.i ⌈s.k⌉₊); omega)
  refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
    (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | (rw [Nat.size_zero]; exact Nat.zero_le _) | (rw [Nat.size_one]; omega) | omega

theorem size_phOutReg_le (b : Bool) : ∀ j, Nat.size (reg (hw 0 0 0 0 0 0 0 0 0 0 0 0 0) (p4 0 0 0 b.toNat)
    (q11 0 0 0 0) (g3 0 0) (p4 0 0 0 0) j) ≤ 1 := by
  have hb : Nat.size b.toNat ≤ 1 := by cases b <;> simp
  refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
    (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
  all_goals first | (rw [Nat.size_zero]; exact Nat.zero_le _) | exact hb

/-- **The phase loop, implemented**: from any phase state satisfying the invariant. -/
theorem huberLoop_impl (k b₀ : ℕ) (baseRS : RS ab) (o : Fin ab) (σin : Fin ab → ℕ) (ho : σin o = 0)
    (base : Rand Bool) (hmass : base.mass = 1) (Kb : ℝ≥0∞) (cb e₁ : ℕ)
    (hbase : ∀ b, Impl (baseRS.den k b σin) base (fun B => Function.update σin o B.toNat)
      (Kb * (((b + 1) ^ cb : ℕ) : ℝ≥0∞)) e₁)
    (hb1 : 1 ≤ base.cost e₁) (s₀ : HuberState) (hs₀ : HInv s₀) {e : ℕ} (he : cb + e₁ ≤ e) (he' : 160 ≤ e) :
    Impl ((huberLoop baseRS o).den k b₀ (phEnc σin s₀)) (Rand.iter s₀ (phaseBody base)) (phOut σin)
      (KHL Kb cb k b₀ (msz σin)) e := by
  classical
  set m := msz σin with hm
  let c : LE (22 + PR + ab) := .var (Fin.castAdd ab (vP 2))
  let dE : (Fin (22 + PR + ab) → ℕ) → HuberState := fun σ =>
    ⟨σ (Fin.castAdd ab (vW 11)), (σ (Fin.castAdd ab (vW 12)) : ℚ) / σ (Fin.castAdd ab (vW 13)),
      (σ (Fin.castAdd ab (vP 0)) : ℚ) / σ (Fin.castAdd ab (vP 1)),
      (σ (Fin.castAdd ab (vW 14)) : ℚ) / σ (Fin.castAdd ab (vW 15))⟩
  let dOut : (Fin (22 + PR + ab) → ℕ) → Bool := fun σ => decide (σ (Fin.castAdd ab (vP 3)) = 1)
  have hdE : ∀ s, HInv s → dE (phEnc σin s) = s := by
    intro s hs
    obtain ⟨hC, -, -⟩ := rat_pos_num_den (show (0 : ℚ) < s.C by linarith [hs.1])
    obtain ⟨hε, -, -⟩ := rat_pos_num_den hs.2.1
    obtain ⟨hk, -, -⟩ := rat_pos_num_den hs.2.2
    simp only [dE, phEnc, phSt, Fin.append_left, reg_vW, reg_vP, hw_11, hw_12, hw_13, hw_14, hw_15, p4_0, p4_1]
    rw [hC, hε, hk]
  have hdOut : ∀ b, dOut (phOut σin b) = b := by
    intro b; cases b <;> simp [dOut, phOut, Fin.append_left, reg_vP, p4_3]
  have hcE : ∀ s, c.eval (phEnc σin s) ≠ 0 := by
    intro s; simp [c, LE.eval, phEnc, phSt, Fin.append_left, reg_vP, p4_2]
  have hcOut : ∀ b, c.eval (phOut σin b) = 0 := by
    intro b; simp [c, LE.eval, phOut, Fin.append_left, reg_vP, p4_2]
  -- the round
  have hstep : ∀ s, HInv s → Impl (Rand.bind ((phaseStep baseRS o).den k b₀ (phEnc σin s)) fun σ' =>
      Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ') (phaseBody base s)
      (Sum.elim (phEnc σin) (phOut σin)) (KPhase Kb cb k b₀ m) e := fun s hs =>
    phaseStep_impl k b₀ baseRS o σin ho base hmass Kb cb e₁ hbase hb1 s hs.1 hs.2.1 hs.2.2 he he'
  -- the loop's tests at a phase state
  have htest : ∀ s, ((condC k b₀ c (phEnc σin s) + 2 * opc k (bitsE b₀ c (phEnc σin s)) : ℕ) : ℝ≥0∞) ≤
      ((5 * 3 ^ 53 * KR k (max b₀ m) : ℕ) : ℝ≥0∞) * ((phaseBody base s).cost e + 1) := by
    intro s
    set A := s.size + Nat.log2 (max s.i ⌈s.k⌉₊)
    have h1 := condC_var_le k b₀ (Fin.castAdd ab (vP 2)) _ σin (A + 1) (size_phReg_le s)
    have h2 := opc_le_KR k (max b₀ m) (A + 1 + 1)
    have h3 : (A + 1 + 1 + 1) ^ 53 ≤ 3 ^ 53 * (A + 1) ^ 53 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 53
    have h4 : condC k b₀ c (phEnc σin s) + 2 * opc k (bitsE b₀ c (phEnc σin s)) ≤
        5 * 3 ^ 53 * KR k (max b₀ m) * (A + 1) ^ 53 := by
      refine h1.trans ?_
      calc 5 * opc k (max (max b₀ m) (A + 1 + 1)) ≤ 5 * (KR k (max b₀ m) * (3 ^ 53 * (A + 1) ^ 53)) :=
            Nat.mul_le_mul_left 5 (h2.trans (Nat.mul_le_mul_left _ h3))
        _ = 5 * 3 ^ 53 * KR k (max b₀ m) * (A + 1) ^ 53 := by
            generalize (3 : ℕ) ^ 53 = T; generalize (A + 1) ^ 53 = P; generalize KR k (max b₀ m) = r; ring
    have h5 := phaseBody_cost_ge base hmass s he'
    calc ((condC k b₀ c (phEnc σin s) + 2 * opc k (bitsE b₀ c (phEnc σin s)) : ℕ) : ℝ≥0∞)
        ≤ ((5 * 3 ^ 53 * KR k (max b₀ m) * (A + 1) ^ 53 : ℕ) : ℝ≥0∞) := by exact_mod_cast h4
      _ = ((5 * 3 ^ 53 * KR k (max b₀ m) : ℕ) : ℝ≥0∞) * (((A + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
          rw [Nat.cast_mul]
      _ ≤ _ := by gcongr; exact h5.trans le_self_add
  have hov : ∀ s, HInv s → (2 * opc k (bitsE b₀ c (phEnc σin s)) : ℝ≥0∞) ≤
      ((5 * 3 ^ 53 * KR k (max b₀ m) : ℕ) : ℝ≥0∞) * ((phaseBody base s).cost e + 1) := by
    intro s _
    refine le_trans ?_ (htest s)
    exact_mod_cast le_add_self
  have hovOut : ∀ b, (2 * opc k (bitsE b₀ c (phOut σin b)) : ℝ≥0∞) ≤
      ((5 * opc k (max (max b₀ m) 2) : ℕ) : ℝ≥0∞) := by
    intro b
    have h1 := condC_var_le k b₀ (Fin.castAdd ab (vP 2)) _ σin 1 (size_phOutReg_le b)
    have : 2 * opc k (bitsE b₀ c (phOut σin b)) ≤ 5 * opc k (max (max b₀ m) 2) := le_trans le_add_self h1
    exact_mod_cast this
  have hcost : ∀ s, 1 ≤ (phaseBody base s).cost e := by
    intro s
    have h1 : (1 : ℝ≥0∞) ≤ (((s.size + Nat.log2 (max s.i ⌈s.k⌉₊) + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast Nat.one_le_pow _ _ (by omega)
    exact h1.trans (phaseBody_cost_ge base hmass s he')
  have hiter := RS.impl_loop_inv (e := e) k b₀ c (phaseStep baseRS o) (phaseBody base) HInv
    (fun s s' hs hD => hs.pres base hD) (phEnc σin) (phOut σin) dE hdE dOut hdOut hcE hcOut _ _ _ hstep hov
    hovOut (fun s _ => hcost s) s₀ hs₀
  refine ⟨fun G => ?_, ?_⟩
  · rw [huberLoop, RS.den, tsum_work, hiter.1 G]
  rw [huberLoop, RS.den, Rand.cost_bind_work]
  simp only [pow_zero, mul_one]
  have hinit : (condC k b₀ c (phEnc σin s₀) : ℝ≥0∞) ≤ ((5 * 3 ^ 53 * KR k (max b₀ m) : ℕ) : ℝ≥0∞) *
      ((Rand.iter s₀ (phaseBody base)).cost e + 1) := by
    refine le_trans ?_ ((htest s₀).trans ?_)
    · exact_mod_cast Nat.le_add_right _ _
    · gcongr; exact cost_iter_ge e s₀ (phaseBody base)
  have hloop := hiter.2
  unfold KHL
  generalize (Rand.iter s₀ (phaseBody base)).cost e = T at hinit hloop
  generalize ((5 * 3 ^ 53 * KR k (max b₀ m) : ℕ) : ℝ≥0∞) = K₀ at hinit hloop
  generalize ((5 * opc k (max (max b₀ m) 2) : ℕ) : ℝ≥0∞) = K₁ at hloop
  generalize KPhase Kb cb k b₀ m = K at hloop
  calc (condC k b₀ c (phEnc σin s₀) : ℝ≥0∞) +
        (Rand.iter (phEnc σin s₀) (loopBodyD k b₀ c ((phaseStep baseRS o).den k b₀))).cost 0
      ≤ K₀ * (T + 1) + 2 * (K + K₀ + K₁) * (T + 1) := add_le_add hinit hloop
    _ = (K₀ + 2 * (K + K₀ + K₁)) * (T + 1) := by ring
    _ ≤ ((K + K₀ + K₁) + 2 * (K + K₀ + K₁)) * (T + 1) := by
        gcongr
        exact le_add_self.trans le_self_add
    _ = 3 * (K + K₀ + K₁) * (T + 1) := by ring

/-! ### The first phase -/

/-- `23 ε_d` and `5 εₙ`: `k₀ = 2.3/(ε/2) = 23 ε_d/(5 εₙ)`. -/
def kNum : LE (22 + PR) := .bin .mul (.const 23) (.var (vP 1))
def kDen : LE (22 + PR) := .bin .mul (.const 5) (.var (vP 0))

/-- Euclid's input `(23 ε_d, 5 εₙ)`. -/
def hIn1 : LS (22 + PR) := lseq [.assign (vG 0) kNum, .assign (vG 1) kDen]

/-- The first phase's state: the reduced `k₀`, `C − 1` and `C` for the walk's geometric draw, `i = 1`, and the
walk's and the phases' flags. -/
def hIn2 : LS (22 + PR) :=
  lseq [.assign (vW 14) (.bin .div kNum (.var (vG 0))), .assign (vW 15) (.bin .div kDen (.var (vG 0))),
    .assign (vW 0) (.bin .sub (.var (vW 12)) (.var (vW 13))), .assign (vW 1) (.var (vW 12)), setC (vW 11) 1,
    setC (vW 18) 1, setC (vP 2) 1, setC (vG 0) 0]

/-- Huber's input: `C = Cₙ/C_d` in the walk's constant registers, `ε = εₙ/ε_d` in the phase's. -/
def hIn (σin : Fin ab → ℕ) (Cn Cd en ed : ℕ) : Fin (22 + PR + ab) → ℕ :=
  Fin.append (reg (hw 0 0 Cn Cd 0 0 0 0 0 0 0 0 0) (p4 en ed 0 0) (q11 0 0 0 0) (g3 0 0) (p4 0 0 0 0)) σin

/-- **Huber's factory** as a random LOOP program: the first phase's state, then the phase loop. -/
def huberRS (baseRS : RS ab) (o : Fin ab) : RS (22 + PR + ab) :=
  .seq (detR hIn1) (.seq (gcdR ab) (.seq (detR hIn2) (huberLoop baseRS o)))

section Init
variable (Cn Cd en ed g : ℕ)

theorem exec_hIn1 : hIn1.exec (reg (hw 0 0 Cn Cd 0 0 0 0 0 0 0 0 0) (p4 en ed 0 0) (q11 0 0 0 0) (g3 0 0)
    (p4 0 0 0 0)) =
    reg (hw 0 0 Cn Cd 0 0 0 0 0 0 0 0 0) (p4 en ed 0 0) (q11 0 0 0 0) (g3 (23 * ed) (5 * en)) (p4 0 0 0 0) := by
  simp only [hIn1, lseq, kNum, kDen, LS.exec, LE.eval, BOp.f, reg_vP, reg_uG, p4_0, p4_1, g3_u0, g3_u1]

theorem exec_hIn2 : hIn2.exec (reg (hw 0 0 Cn Cd 0 0 0 0 0 0 0 0 0) (p4 en ed 0 0) (q11 0 0 0 0) (g3 g 0)
    (p4 0 0 0 0)) =
    reg (hw (Cn - Cd) Cn Cn Cd (23 * ed / g) (5 * en / g) 0 1 0 0 1 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0)
      (p4 0 0 0 0) := by
  simp only [hIn2, lseq, setC, kNum, kDen, LS.exec, LE.eval, BOp.f, reg_vW, reg_vP, reg_vG, reg_uW, reg_uP, reg_uG,
    hw_12, hw_13, hw_u0, hw_u1, hw_u11, hw_u14, hw_u15, hw_u18, g3_0, g3_u0, p4_0, p4_1, p4_u2]

theorem hIn_straight : hIn1.Straight ∧ hIn2.Straight := by
  simp [hIn1, hIn2, lseq, setC, kNum, kDen, LS.Straight]

theorem hIn_steps (r : Fin (22 + PR) → ℕ) : hIn1.steps r ≤ 100 ∧ hIn2.steps r ≤ 100 := by
  simp [hIn1, hIn2, lseq, setC, kNum, kDen, LS.steps, LE.steps]

theorem size_23 : Nat.size 23 = 5 := by decide
theorem size_5 : Nat.size 5 = 3 := by decide

theorem hIn1_bm (M : ℕ) : hIn1.bm M ≤ 16 * M + 32 := by
  simp only [hIn1, lseq, kNum, kDen, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, size_23, size_5]
  omega

theorem hIn2_bm (M : ℕ) : hIn2.bm M ≤ 16 * M + 32 := by
  simp only [hIn2, lseq, setC, kNum, kDen, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, size_23, size_5, Nat.size_zero,
    Nat.size_one]
  omega

end Init

/-! ### Huber's factory -/

/-- The phase's cost pays for a polynomial of degree `e` in the size of its constants (the walk's first step). -/
theorem phaseBody_cost_ge_e (base : Rand Bool) (hmass : base.mass = 1) (s : HuberState) (e : ℕ) :
    (((s.size + Nat.log2 s.i + 1) ^ e : ℕ) : ℝ≥0∞) ≤ (phaseBody base s).cost e := by
  have h3 := walkBody_cost_eq e base hmass s.C s.k s.size s.i
  have h4 := cost_iter_ge e s.i (walkBody base s.C s.k s.size)
  refine le_trans ?_ (le_trans h4 ?_)
  · rw [h3]; exact le_self_add.trans le_self_add
  · rw [phaseBody_cost]; exact le_self_add

/-- The constant of Huber's factory. -/
def KHuber (Kb : ℝ≥0∞) (cb k b m : ℕ) : ℝ≥0∞ :=
  KHL Kb cb k b m + ((1500 * 129 ^ 53 * KR k (max b m) : ℕ) : ℝ≥0∞)

/-- **Huber's factory, implemented** ([H, §2.2]): on input `C ≥ 2` and `0 < ε ≤ 0.644` (each a reduced fraction,
`ε₀ = min(ε, 0.644) = ε`), with a base coin implemented on the region `σin` (output at `o`). -/
theorem huber_impl (k b₀ : ℕ) (baseRS : RS ab) (o : Fin ab) (σin : Fin ab → ℕ) (ho : σin o = 0)
    (base : Rand Bool) (hmass : base.mass = 1) (Kb : ℝ≥0∞) (cb e₁ : ℕ)
    (hbase : ∀ b, Impl (baseRS.den k b σin) base (fun B => Function.update σin o B.toNat)
      (Kb * (((b + 1) ^ cb : ℕ) : ℝ≥0∞)) e₁)
    (hb1 : 1 ≤ base.cost e₁) (C ε : ℚ) (hC : 2 ≤ C) (hε : 0 < ε) (hε1 : ε ≤ 161 / 250)
    {e : ℕ} (he : cb + e₁ ≤ e) (he' : 160 ≤ e) :
    Impl ((huberRS baseRS o).den k b₀ (hIn σin C.num.toNat C.den ε.num.toNat ε.den)) (huber base C ε)
      (phOut σin) (KHuber Kb cb k b₀ (msz σin)) e := by
  classical
  set m := msz σin with hm
  have hCd0 : 0 < C.den := C.den_pos
  have hed0 : 0 < ε.den := ε.den_pos
  obtain ⟨hεq, -, hen0⟩ := rat_pos_num_den hε
  set k₀ : ℚ := 2.3 / (ε / 2) with hk₀
  have hk₀q : k₀ = ((23 * ε.den : ℕ) : ℚ) / ((5 * ε.num.toNat : ℕ) : ℚ) := by
    have hd : (ε.den : ℚ) ≠ 0 := by exact_mod_cast hed0.ne'
    have hne : (ε.num.toNat : ℚ) = ε * ε.den := (div_eq_iff hd).1 hεq
    rw [hk₀]; push_cast; rw [hne]
    have hε0 : ε ≠ 0 := hε.ne'
    field_simp; norm_num
  obtain ⟨hkn, hkd⟩ := rat_red_eq (by omega : 0 < 5 * ε.num.toNat) hk₀q
  let s₀ : HuberState := ⟨1, C, ε, k₀⟩
  have hs₀I : HInv s₀ := ⟨hC, hε, by simp only [s₀, hk₀]; positivity⟩
  have hhub : huber base C ε = Rand.iter s₀ (phaseBody base) := by
    show Rand.iter (⟨1, C, min ε (161 / 250), 2.3 / (min ε (161 / 250) / 2)⟩ : HuberState) (phaseBody base) = _
    rw [min_eq_left hε1]
  have hphEnc : phEnc σin s₀ = Fin.append (reg (hw (C.num.toNat - C.den) C.num.toNat C.num.toNat C.den
      (23 * ε.den / Nat.gcd (23 * ε.den) (5 * ε.num.toNat)) (5 * ε.num.toNat / Nat.gcd (23 * ε.den) (5 * ε.num.toNat))
      0 1 0 0 1 0 0) (p4 ε.num.toNat ε.den 1 0) (q11 0 0 0 0) (g3 0 0) (p4 0 0 0 0)) σin := by
    show phSt σin C.num.toNat C.den ε.num.toNat ε.den k₀.num.toNat k₀.den 1 = _
    rw [hkn, hkd]; rfl
  have hL := huberLoop_impl k b₀ baseRS o σin ho base hmass Kb cb e₁ hbase hb1 s₀ hs₀I he he'
  rw [hphEnc, ← hhub] at hL
  refine ⟨fun G => ?_, ?_⟩
  · rw [huberRS, law_seq, hIn, law_detR, exec_hIn1, law_seq, law_gcdR, law_seq, law_detR, exec_hIn2]
    exact hL.1 G
  -- the cost: the first phase's state, then the loop
  have hcseq : ∀ (P Q : RS (22 + PR + ab)) τ, ((RS.seq P Q).den k b₀ τ).cost 0 =
      (P.den k b₀ τ).cost 0 + ∑' x, (P.den k b₀ τ).dist x * (Q.den k b₀ x).cost 0 := fun P Q τ => by
    rw [RS.den, cost_bind]
  rw [huberRS, hcseq, hIn, law_detR, exec_hIn1, hcseq, law_gcdR, hcseq, law_detR, exec_hIn2]
  set Cn := C.num.toNat with hCn
  set Cd := C.den with hCd
  set en := ε.num.toNat with hen
  set ed := ε.den with hed
  set g := Nat.gcd (23 * ed) (5 * en) with hg
  set L := s₀.size with hLdef
  have hsz : Nat.size Cn ≤ L ∧ Nat.size Cd ≤ L ∧ Nat.size en ≤ L ∧ Nat.size ed ≤ L := by
    have a1 : Nat.size Cn ≤ bitSize C := size_num_le C
    have a2 : Nat.size Cd ≤ bitSize C := size_den_le C
    have a3 : Nat.size en ≤ bitSize ε := size_num_le ε
    have a4 : Nat.size ed ≤ bitSize ε := size_den_le ε
    have hL' : L = bitSize C + bitSize ε + bitSize k₀ := rfl
    omega
  obtain ⟨sCn, sCd, sen, sed⟩ := hsz
  have h23 : Nat.size (23 * ed) ≤ L + 6 := (size_mul_le' 23 ed).trans (by rw [size_23]; omega)
  have h5 : Nat.size (5 * en) ≤ L + 6 := (size_mul_le' 5 en).trans (by rw [size_5]; omega)
  have hgs : Nat.size g ≤ L + 6 :=
    (Nat.size_le_size (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _))).trans h23
  have hr0 : ∀ j, Nat.size (reg (hw 0 0 Cn Cd 0 0 0 0 0 0 0 0 0) (p4 en ed 0 0) (q11 0 0 0 0) (g3 0 0)
      (p4 0 0 0 0) j) ≤ L + 6 := by
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals first | (rw [Nat.size_zero]; exact Nat.zero_le _) | omega
  have hr1 : ∀ j, Nat.size (reg (hw 0 0 Cn Cd 0 0 0 0 0 0 0 0 0) (p4 en ed 0 0) (q11 0 0 0 0)
      (g3 (23 * ed) (5 * en)) (p4 0 0 0 0) j) ≤ L + 6 := by
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals first | (rw [Nat.size_zero]; exact Nat.zero_le _) | omega
  have hr2 : ∀ j, Nat.size (reg (hw 0 0 Cn Cd 0 0 0 0 0 0 0 0 0) (p4 en ed 0 0) (q11 0 0 0 0) (g3 g 0)
      (p4 0 0 0 0) j) ≤ L + 6 := by
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals first | (rw [Nat.size_zero]; exact Nat.zero_le _) | omega
  have hc1 := cost_detR_le k b₀ hIn1 hIn_straight.1 _ σin (L + 6) 100 (16 * (L + 6) + 32) hr0
    (hIn_steps _).1 (hIn1_bm _)
  have hc2 := cost_gcdR_le k b₀ _ _ _ _ σin (23 * ed) (5 * en) (L + 6) h23 h5 hr1
  have hc3 := cost_detR_le k b₀ hIn2 hIn_straight.2 _ σin (L + 6) 100 (16 * (L + 6) + 32) hr2
    (hIn_steps _).2 (hIn2_bm _)
  rw [← hm] at hc1 hc2 hc3
  have hN : 100 * opc k (max (max b₀ m) (max (L + 6 + 1) (16 * (L + 6) + 32))) +
      (4 * (L + 6) + 3) * (45 * opc k (max (max b₀ m) (L + 6 + 1))) +
      100 * opc k (max (max b₀ m) (max (L + 6 + 1) (16 * (L + 6) + 32))) ≤
      1500 * 129 ^ 53 * KR k (max b₀ m) * (L + 1) ^ 54 := by
    have o1 : opc k (max (max b₀ m) (max (L + 6 + 1) (16 * (L + 6) + 32))) ≤
        opc k (max (max b₀ m) (16 * (L + 6) + 32)) := opc_mono' (by omega)
    have o2 : opc k (max (max b₀ m) (L + 6 + 1)) ≤ opc k (max (max b₀ m) (16 * (L + 6) + 32)) :=
      opc_mono' (by omega)
    have o3 := opc_le_KR k (max b₀ m) (16 * (L + 6) + 32)
    have o4 : (16 * (L + 6) + 32 + 1) ^ 53 ≤ 129 ^ 53 * (L + 1) ^ 53 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 53
    rw [show (L + 1) ^ 54 = (L + 1) ^ 53 * (L + 1) from pow_succ _ _]
    generalize opc k (max (max b₀ m) (max (L + 6 + 1) (16 * (L + 6) + 32))) = O1 at o1 ⊢
    generalize opc k (max (max b₀ m) (L + 6 + 1)) = O2 at o2 ⊢
    generalize opc k (max (max b₀ m) (16 * (L + 6) + 32)) = O at o1 o2 o3
    generalize KR k (max b₀ m) = R at o3 ⊢
    generalize (16 * (L + 6) + 32 + 1) ^ 53 = P at o3 o4
    generalize (129 : ℕ) ^ 53 = T at o4 ⊢
    generalize (L + 1) ^ 53 = Q at o4 ⊢
    have hO : O ≤ R * (T * Q) := o3.trans (Nat.mul_le_mul_left _ o4)
    calc 100 * O1 + (4 * (L + 6) + 3) * (45 * O2) + 100 * O1
        ≤ 100 * O + (4 * (L + 6) + 3) * (45 * O) + 100 * O := by gcongr
      _ = (200 + (4 * (L + 6) + 3) * 45) * O := by ring
      _ ≤ (1500 * (L + 1)) * (R * (T * Q)) := Nat.mul_le_mul (by omega) hO
      _ = 1500 * T * R * (Q * (L + 1)) := by ring
  have hT : (((L + 1) ^ 54 : ℕ) : ℝ≥0∞) ≤ (huber base C ε).cost e := by
    rw [hhub]
    have h1 := phaseBody_cost_ge_e base hmass s₀ e
    have h2 := cost_iter_ge e s₀ (phaseBody base)
    have h3 : (L + 1) ^ 54 ≤ (s₀.size + Nat.log2 s₀.i + 1) ^ e := by
      have : Nat.log2 s₀.i = 0 := by
        show Nat.log2 1 = 0
        first | rfl | decide | rw [Nat.log2_eq_log_two, Nat.log_one_right]
      rw [this, ← hLdef]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans (by exact_mod_cast h3) (h1.trans h2)
  have hloop := hL.2
  unfold KHuber
  generalize (huber base C ε).cost e = T at hT hloop
  calc _ ≤ ((100 * opc k (max (max b₀ m) (max (L + 6 + 1) (16 * (L + 6) + 32))) : ℕ) : ℝ≥0∞) +
        ((((4 * (L + 6) + 3) * (45 * opc k (max (max b₀ m) (L + 6 + 1)))) : ℕ) : ℝ≥0∞) +
        ((100 * opc k (max (max b₀ m) (max (L + 6 + 1) (16 * (L + 6) + 32))) : ℕ) : ℝ≥0∞) +
        KHL Kb cb k b₀ m * (T + 1) := by
        rw [← add_assoc, ← add_assoc]
        gcongr
    _ ≤ ((1500 * 129 ^ 53 * KR k (max b₀ m) * (L + 1) ^ 54 : ℕ) : ℝ≥0∞) + KHL Kb cb k b₀ m * (T + 1) := by
        gcongr
        exact_mod_cast hN
    _ ≤ ((1500 * 129 ^ 53 * KR k (max b₀ m) : ℕ) : ℝ≥0∞) * (T + 1) + KHL Kb cb k b₀ m * (T + 1) := by
        gcongr
        rw [Nat.cast_mul]
        gcongr
        exact hT.trans le_self_add
    _ = _ := by ring

end Comp
end
end RM
end RegularSampling
