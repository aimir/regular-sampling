/-
  M5, random LOOP components: Huber's walk (`Rand.huberWalk`) as a LOOP `while` over the walk step.

  `walkRS_impl`: from any position `i₀`, the loop implements `huberWalk base C k sz i₀` with the constant
  `KWalk`. The step at position `i` is `walkStep_cost` with the walk's declared size `walkAi = sz + log₂ max(i, ⌈k⌉)`
  (the inflation of `walkBody`); the final loop test, whose state holds the exit position `i − 1 + G`, is paid in
  expectation over the geometric draw (`RS.loop_cost_le_xi`).
-/
import RegularSampling.Machine.RM.RSWalkCost
import RegularSampling.Machine.RM.NLoopInv

namespace RegularSampling
namespace RM
open scoped ENNReal
open RegularSampling.Rand
noncomputable section
namespace Comp

variable {ab : ℕ}

/-- Huber's walk: walk steps while the loop flag is set. -/
def walkRS (baseRS : RS ab) (o : Fin ab) : RS (22 + ab) := .loop (.var (hv ab 18)) (walkStep baseRS o)

section Reads
variable (Cn Cd kn kd g i hB hG fl res tmp : ℕ)
theorem hs18 : hs Cn Cd kn kd g i hB hG fl res tmp 18 = fl := rfl
theorem hs19 : hs Cn Cd kn kd g i hB hG fl res tmp 19 = res := rfl
end Reads

theorem append_hv (h : Fin 22 → ℕ) (σ : Fin ab → ℕ) (j : Fin 22) : Fin.append h σ (hv ab j) = h j :=
  congrFun (append_comp_hv h σ) j

/-- A walk branch that continues stays below `k`. -/
theorem walkBranch_inl_lt {k : ℚ} {i : ℕ} {B : Bool} {g i' : ℕ} (h : walkBranch k i B g = .inl i') :
    (i' : ℚ) < k := by
  unfold walkBranch at h
  generalize i - 1 + (if B = true then 0 else g) = j at h
  by_cases h1 : j = 0
  · simp [h1] at h
  · by_cases h2 : k ≤ (j : ℚ)
    · simp [h1, h2] at h
    · simp only [h1, h2, if_false] at h
      cases h; exact not_le.1 h2

/-- Sums against a walk step's law. -/
theorem tsum_walkBody (base : Rand Bool) (C k : ℚ) (sz i : ℕ) (H : ℕ ⊕ Option ℕ → ℝ≥0∞) :
    ∑' y, (walkBody base C k sz i).dist y * H y =
      ∑' B, base.dist B * ∑' g, (geometric ((C - 1) / C)).dist g * H (walkBranch k i B g) := by
  rw [walkBody, tsum_work, tsum_bind]
  refine tsum_congr fun B => ?_
  rw [dist_inflate, tsum_bind]
  refine congrArg (HMul.hMul (base.dist B)) (tsum_congr fun g => ?_)
  rw [dist_inflate, tsum_rpure]

/-- The inflated geometric draw pays `(A + 1)^53`. -/
theorem walk_Y_ge (A : ℕ) (C : ℚ) {e : ℕ} (he : 160 ≤ e) :
    (((A + 1) ^ 53 : ℕ) : ℝ≥0∞) ≤ (inflate A (geometric ((C - 1) / C))).cost e := by
  have hg1 : 1 ≤ (geometric ((C - 1) / C)).cost 107 := by
    refine le_trans ?_ (cost_iter_ge 107 1 (geomBody ((C - 1) / C)))
    rw [geomBody_cost]
    exact le_trans (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) le_self_add
  have hYA : (((A + 1) ^ 53 : ℕ) : ℝ≥0∞) * (geometric ((C - 1) / C)).cost 107 ≤
      (inflate A (geometric ((C - 1) / C))).cost e := by
    refine le_trans ?_ (cost_inflate_ge e 53 A (by omega) _)
    gcongr; exact cost_mono_exp (by omega) _
  exact le_trans (le_mul_of_one_le_right zero_le hg1) hYA

/-- The walk's ratio of a polynomial in the state's size to the inflated geometric cost. -/
def KWQ (k b m : ℕ) : ℝ≥0∞ := (KR k (max b m) : ℝ≥0∞) * (((2 * m + 5) ^ 53 * 2 ^ 106 : ℕ) : ℝ≥0∞)

/-- The geometric coefficient of a walk step. -/
def KWT (k b m : ℕ) : ℝ≥0∞ := (KR k (max b m) : ℝ≥0∞) * ((KWG : ℝ≥0∞) +
  (((2 * m + 5) ^ 53 * 2 ^ 106 : ℕ) : ℝ≥0∞) * (6 + 83 * (1 + 2 ^ 53 * halfSum 53)))

/-- The walk's constant. -/
def KWalk (Kb : ℝ≥0∞) (cb k b m : ℕ) : ℝ≥0∞ :=
  2 * (2 * Kb * (((b + 1) ^ cb * 2 ^ cb : ℕ) : ℝ≥0∞) + KWT k b m + 2 * KWQ k b m +
    2 * KWQ k b m * (1 + 2 ^ 53 * halfSum 53)) + 3 * KWQ k b m

/-- The loop test's `opc` at an encoded walk state, against the walk size `A` and a geometric size `s`. -/
theorem opc_walkEnc_le (k b₀ b : ℕ) (hbb : b₀ ≤ max b (A + 1)) (σin : Fin ab → ℕ) (Cn Cd kn kd s : ℕ)
    (hA1 : Nat.size Cn ≤ A + 1)
    (hA2 : Nat.size Cd ≤ A + 1) (hA3 : Nat.size kn ≤ A + 1) (hA4 : Nat.size kd ≤ A + 1) (y : ℕ ⊕ Option ℕ)
    (hy : Nat.size (walkPos y) ≤ A + 1 + s + 1) :
    (opc k (bitsE b₀ (.var (hv ab 18)) (Fin.append (walkEnc Cn Cd kn kd y) σin)) : ℝ≥0∞) ≤
      KWQ k b (msz σin) * (((A + 1) ^ 53 : ℕ) : ℝ≥0∞) * (((s + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
  set m := msz σin
  have h1 := msz_append_le (walkEnc Cn Cd kn kd y) σin
  have h2 := msz_walkEnc_le' Cn Cd kn kd (A + 1 + s + 1) (by omega) (by omega) (by omega) (by omega) (by omega) y hy
  have hW : bitsE b₀ (.var (hv ab 18)) (Fin.append (walkEnc Cn Cd kn kd y) σin) ≤ max b (2 * (m + A + s + 4)) := by
    simp only [bitsE, LE.mb]
    omega
  have h3 : opc k (bitsE b₀ (.var (hv ab 18)) (Fin.append (walkEnc Cn Cd kn kd y) σin)) ≤
      KR k (max b m) * ((2 * m + 5) ^ 53 * 2 ^ 106) * (A + 1) ^ 53 * (s + 1) ^ 53 := by
    refine (opc_mono' hW).trans ((opc_walk_le k b m A s).trans ?_)
    have hK := KR_mono (k := k) (le_max_left b m)
    calc KR k b * ((2 * m + 5) ^ 53 * (2 ^ 53 * (A + 1) ^ 53) * (2 ^ 53 * (s + 1) ^ 53))
        ≤ KR k (max b m) * ((2 * m + 5) ^ 53 * (2 ^ 53 * (A + 1) ^ 53) * (2 ^ 53 * (s + 1) ^ 53)) :=
          Nat.mul_le_mul_right _ hK
      _ = KR k (max b m) * ((2 * m + 5) ^ 53 * 2 ^ 106) * (A + 1) ^ 53 * (s + 1) ^ 53 := by
          generalize KR k (max b m) = r
          generalize (2 * m + 5) ^ 53 = M5
          generalize (A + 1) ^ 53 = P
          generalize (s + 1) ^ 53 = S
          rw [show (2 : ℕ) ^ 106 = 2 ^ 53 * 2 ^ 53 by rw [← pow_add]]
          generalize (2 : ℕ) ^ 53 = T
          ring
  unfold KWQ
  exact_mod_cast h3

/-- The size of a walk branch's position. -/
theorem size_walkPos_branch_le (k : ℚ) (i : ℕ) (B : Bool) (g M : ℕ) (hMi : Nat.size i ≤ M) :
    Nat.size (walkPos (walkBranch k i B g)) ≤ M + Nat.size g + 1 := by
  refine (Nat.size_le_size (walkPos_branch_le k i B g)).trans (Nat.size_le.2 ?_)
  have a1 := Nat.lt_size_self i
  have a2 := Nat.lt_size_self g
  have b1 : 2 ^ Nat.size i ≤ 2 ^ (M + Nat.size g) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have b2 : 2 ^ Nat.size g ≤ 2 ^ (M + Nat.size g) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]; omega

/-- The walk's declared size at position `i`: the phase constants and `max(i, ⌈k⌉)`. -/
def walkAi (sz kn kd i : ℕ) : ℕ := sz + Nat.log2 (max i ⌈(kn : ℚ) / kd⌉₊)

theorem size_le_walkAi (sz kn kd i : ℕ) : Nat.size i ≤ walkAi sz kn kd i + 1 := by
  unfold walkAi
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp
  · have h1 : Nat.size i ≤ Nat.log2 i + 1 := Nat.size_le.2 Nat.lt_log2_self
    have h2 : Nat.log2 i ≤ Nat.log2 (max i ⌈(kn : ℚ) / kd⌉₊) := log2_mono (le_max_left _ _)
    omega

/-- **Huber's walk, implemented**: the walk loop against `huberWalk`, from any position. -/
theorem walkRS_impl (k b₀ : ℕ) (baseRS : RS ab) (o : Fin ab) (σin : Fin ab → ℕ) (ho : σin o = 0)
    (base : Rand Bool) (hmass : base.mass = 1) (Kb : ℝ≥0∞) (cb e₁ : ℕ)
    (hbase : ∀ b, Impl (baseRS.den k b σin) base (fun B => Function.update σin o B.toNat)
      (Kb * (((b + 1) ^ cb : ℕ) : ℝ≥0∞)) e₁)
    (hb1 : 1 ≤ base.cost e₁)
    (Cn Cd kn kd : ℕ) (hkd : 0 < kd) (hCd : 0 < Cd) (hCC : Cd ≤ Cn) (hC2 : 2 * Cd ≤ Cn) (C : ℚ)
    (hC : (Cn : ℚ) / Cd = C) (hcop : Nat.Coprime Cn Cd) (sz : ℕ)
    (hS1 : Nat.size Cn ≤ sz + 1) (hS2 : Nat.size Cd ≤ sz + 1) (hS3 : Nat.size kn ≤ sz + 1)
    (hS4 : Nat.size kd ≤ sz + 1)
    (hc1 : Nat.size Cn + 1 ≤ 1 * (bitSize ((C - 1) / C) + 1))
    (i₀ : ℕ) (b : ℕ) (hb : b₀ ≤ max b (sz + 1)) {e : ℕ} (he : cb + e₁ ≤ e) (he' : 160 ≤ e) :
    Impl ((walkRS baseRS o).den k b₀ (Fin.append (walkH Cn Cd kn kd i₀ 1 0) σin))
      (huberWalk base C ((kn : ℚ) / kd) sz i₀) (fun r => Fin.append (walkEnc Cn Cd kn kd (.inr r)) σin)
      (KWalk Kb cb k b (msz σin)) e := by
  classical
  set m := msz σin with hm
  let Ai : ℕ → ℕ := fun i => walkAi sz kn kd i
  let X : ℕ → ℝ≥0∞ := fun i => (inflate (Ai i) base).cost e
  let Y : ℕ → ℝ≥0∞ := fun i => (inflate (Ai i) (geometric ((C - 1) / C))).cost e
  have hAs : ∀ i, Nat.size Cn ≤ Ai i + 1 ∧ Nat.size Cd ≤ Ai i + 1 ∧ Nat.size kn ≤ Ai i + 1 ∧
      Nat.size kd ≤ Ai i + 1 := fun i => by simp only [Ai, walkAi]; omega
  have hsi : ∀ i, Nat.size i ≤ Ai i + 1 := fun i => size_le_walkAi sz kn kd i
  have hbA : ∀ i, b₀ ≤ max b (Ai i + 1) := fun i => by simp only [Ai, walkAi]; omega
  have hYA : ∀ i, (((Ai i + 1) ^ 53 : ℕ) : ℝ≥0∞) ≤ Y i := fun i => walk_Y_ge (Ai i) C he'
  let c : LE (22 + ab) := .var (hv ab 18)
  let body := walkBody base C ((kn : ℚ) / kd) sz
  let E : ℕ → Fin (22 + ab) → ℕ := fun i => Fin.append (walkH Cn Cd kn kd i 1 0) σin
  let Eout : Option ℕ → Fin (22 + ab) → ℕ := fun r => Fin.append (walkEnc Cn Cd kn kd (.inr r)) σin
  have hF : Sum.elim E Eout = fun x => Fin.append (walkEnc Cn Cd kn kd x) σin := by
    funext x; rcases x with i | r <;> rfl
  let dE : (Fin (22 + ab) → ℕ) → ℕ := fun σ => σ (hv ab 11)
  let dOut : (Fin (22 + ab) → ℕ) → Option ℕ := fun σ => if σ (hv ab 19) = 0 then none else some (σ (hv ab 11))
  have hdE : ∀ i, dE (E i) = i := fun i => by simp only [dE, E, append_hv, walkH, hs11]
  have hdOut : ∀ r, dOut (Eout r) = r := by
    intro r; rcases r with _ | i
    · simp only [dOut, Eout, append_hv, walkEnc, walkH, hs19]; simp
    · simp only [dOut, Eout, append_hv, walkEnc, walkH, hs19, hs11]; simp
  have hcE : ∀ i, c.eval (E i) ≠ 0 := fun i => by simp only [c, LE.eval, E, append_hv, walkH, hs18]; norm_num
  have hcOut : ∀ r, c.eval (Eout r) = 0 := by
    intro r; rcases r with _ | i <;> simp only [c, LE.eval, Eout, append_hv, walkEnc, walkH, hs18]
  -- the step's law, at every position
  have hlawT : ∀ i, Impl (Rand.bind ((walkStep baseRS o).den k b₀ (E i)) fun σ' =>
      Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ') (body i) (Sum.elim E Eout) ⊤ e := by
    intro i
    rw [hF]
    refine Impl.top_of_law fun G => ?_
    rw [tsum_bind]
    simp_rw [tsum_work, tsum_rpure]
    exact walkStep_law k b₀ baseRS o σin ho base (fun b H => (hbase b).1 H) Cn Cd kn kd hkd hCd hCC C hC hcop sz i G
  -- the step's declared cost
  have hbody : ∀ i, (body i).cost e = ((sz + Nat.log2 i + 1) ^ e : ℕ) + X i + Y i := fun i =>
    walkBody_cost_eq e base hmass C _ sz i
  have hcost : ∀ i, 1 ≤ (body i).cost e := by
    intro i
    rw [hbody]
    have : (1 : ℝ≥0∞) ≤ ((sz + Nat.log2 i + 1) ^ e : ℕ) := by exact_mod_cast Nat.one_le_pow _ _ (by omega)
    exact le_trans this (le_trans le_self_add le_self_add)
  have hXc : ∀ i, X i ≤ (body i).cost e + 1 := by
    intro i; rw [hbody]
    exact le_trans (le_trans le_add_self le_self_add) le_self_add
  have hYc : ∀ i, Y i ≤ (body i).cost e + 1 := by
    intro i; rw [hbody]
    exact le_trans le_add_self le_self_add
  -- the step, with its cost
  have hstep : ∀ i : ℕ, True → Impl (Rand.bind ((walkStep baseRS o).den k b₀ (E i)) fun σ' =>
      Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ') (body i) (Sum.elim E Eout)
      (2 * Kb * (((b + 1) ^ cb * 2 ^ cb : ℕ) : ℝ≥0∞) + KWT k b m) e := by
    intro i _
    refine ⟨(hlawT i).1, ?_⟩
    obtain ⟨hA1, hA2, hA3, hA4⟩ := hAs i
    have hc := walkStep_cost k b₀ baseRS o σin ho base Kb cb e₁ hbase hb1 Cn Cd kn kd hkd hCd hCC hC2 C hC hcop sz
      (Ai i) hA1 hA2 hA3 hA4 hc1 i (hsi i) b (hbA i) he he'
    refine hc.trans ?_
    unfold KWT
    calc 2 * Kb * (((b + 1) ^ cb * 2 ^ cb : ℕ) : ℝ≥0∞) * X i + (KR k (max b m) : ℝ≥0∞) * ((KWG : ℝ≥0∞) +
          (((2 * m + 5) ^ 53 * 2 ^ 106 : ℕ) : ℝ≥0∞) * (6 + 83 * (1 + 2 ^ 53 * halfSum 53))) * Y i
        ≤ 2 * Kb * (((b + 1) ^ cb * 2 ^ cb : ℕ) : ℝ≥0∞) * ((body i).cost e + 1) +
          (KR k (max b m) : ℝ≥0∞) * ((KWG : ℝ≥0∞) + (((2 * m + 5) ^ 53 * 2 ^ 106 : ℕ) : ℝ≥0∞) *
            (6 + 83 * (1 + 2 ^ 53 * halfSum 53))) * ((body i).cost e + 1) := by
          gcongr
          · exact hXc i
          · exact hYc i
      _ = _ := by ring
  -- the loop's overhead at a continuing state
  have hov : ∀ i : ℕ, True →
      (2 * opc k (bitsE b₀ c (E i)) : ℝ≥0∞) ≤ 2 * KWQ k b m * ((body i).cost e + 1) := by
    intro i _
    obtain ⟨hA1, hA2, hA3, hA4⟩ := hAs i
    have h1 := opc_walkEnc_le k b₀ b (hbA i) σin Cn Cd kn kd 0 hA1 hA2 hA3 hA4 (.inl i)
      (by simp only [walkPos]; have := hsi i; omega)
    have h2 : (opc k (bitsE b₀ c (E i)) : ℝ≥0∞) ≤ KWQ k b m * Y i := by
      refine h1.trans ?_
      rw [zero_add, one_pow, Nat.cast_one, mul_one]
      gcongr
      exact hYA i
    calc (2 * opc k (bitsE b₀ c (E i)) : ℝ≥0∞) ≤ 2 * (KWQ k b m * Y i) := by gcongr
      _ ≤ 2 * (KWQ k b m * ((body i).cost e + 1)) := by gcongr; exact hYc i
      _ = _ := by ring
  -- the exit overhead, in expectation over the round
  have hC2' : (2 : ℚ) ≤ C := by
    rw [← hC, le_div_iff₀ (by exact_mod_cast hCd)]; exact_mod_cast hC2
  have hq0 : (1 : ℚ) / 2 ≤ (C - 1) / C := by rw [le_div_iff₀ (by linarith)]; linarith
  have hq1 : (C - 1) / C ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hEg : ∑' g, (geometric ((C - 1) / C)).dist g * (((Nat.size g + 1) ^ 53 : ℕ) : ℝ≥0∞) ≤
      1 + 2 ^ 53 * halfSum 53 := by
    refine (tsum_geom_size _ hq0 hq1 1).trans (le_of_eq ?_)
    norm_num
  have hovE : ∀ i : ℕ, True → ∑' y, (body i).dist y *
      Sum.elim (fun _ => 0) (fun r => ((2 * opc k (bitsE b₀ c (Eout r)) : ℕ) : ℝ≥0∞)) y ≤
      2 * KWQ k b m * (1 + 2 ^ 53 * halfSum 53) * ((body i).cost e + 1) := by
    intro i _
    obtain ⟨hA1, hA2, hA3, hA4⟩ := hAs i
    rw [tsum_walkBody]
    have hpt : ∀ B g, Sum.elim (fun _ => (0 : ℝ≥0∞)) (fun r => ((2 * opc k (bitsE b₀ c (Eout r)) : ℕ) : ℝ≥0∞))
        (walkBranch ((kn : ℚ) / kd) i B g) ≤
        2 * KWQ k b m * (((Ai i + 1) ^ 53 : ℕ) : ℝ≥0∞) * (((Nat.size g + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
      intro B g
      have h1 := opc_walkEnc_le k b₀ b (hbA i) σin Cn Cd kn kd (Nat.size g) hA1 hA2 hA3 hA4
        (walkBranch ((kn : ℚ) / kd) i B g) (size_walkPos_branch_le _ i B g (Ai i + 1) (hsi i))
      rcases hy : walkBranch ((kn : ℚ) / kd) i B g with i' | r
      · exact zero_le
      · rw [hy] at h1
        simp only [Sum.elim_inr]
        rw [Nat.cast_mul, Nat.cast_ofNat]
        calc 2 * (opc k (bitsE b₀ c (Eout r)) : ℝ≥0∞) ≤ 2 * (KWQ k b m * (((Ai i + 1) ^ 53 : ℕ) : ℝ≥0∞) *
              (((Nat.size g + 1) ^ 53 : ℕ) : ℝ≥0∞)) := by gcongr
          _ = _ := by
            generalize (((Ai i + 1) ^ 53 : ℕ) : ℝ≥0∞) = P
            generalize (((Nat.size g + 1) ^ 53 : ℕ) : ℝ≥0∞) = S
            ring
    have hB : ∀ B, ∑' g, (geometric ((C - 1) / C)).dist g * Sum.elim (fun _ => (0 : ℝ≥0∞))
        (fun r => ((2 * opc k (bitsE b₀ c (Eout r)) : ℕ) : ℝ≥0∞)) (walkBranch ((kn : ℚ) / kd) i B g) ≤
        2 * KWQ k b m * (((Ai i + 1) ^ 53 : ℕ) : ℝ≥0∞) * (1 + 2 ^ 53 * halfSum 53) := by
      intro B
      calc _ ≤ ∑' g, (geometric ((C - 1) / C)).dist g * (2 * KWQ k b m * (((Ai i + 1) ^ 53 : ℕ) : ℝ≥0∞) *
            (((Nat.size g + 1) ^ 53 : ℕ) : ℝ≥0∞)) := tsum_le_tsum fun g => by gcongr; exact hpt B g
        _ = 2 * KWQ k b m * (((Ai i + 1) ^ 53 : ℕ) : ℝ≥0∞) *
            ∑' g, (geometric ((C - 1) / C)).dist g * (((Nat.size g + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
            rw [← ENNReal.tsum_mul_left]
            refine tsum_congr fun g => ?_
            generalize (((Ai i + 1) ^ 53 : ℕ) : ℝ≥0∞) = P
            generalize (((Nat.size g + 1) ^ 53 : ℕ) : ℝ≥0∞) = S
            ring
        _ ≤ _ := by gcongr
    calc _ ≤ 2 * KWQ k b m * (((Ai i + 1) ^ 53 : ℕ) : ℝ≥0∞) * (1 + 2 ^ 53 * halfSum 53) :=
          tsum_le_of_supp' base _ _ fun B _ => hB B
      _ ≤ 2 * KWQ k b m * ((body i).cost e + 1) * (1 + 2 ^ 53 * halfSum 53) := by
          gcongr; exact (hYA i).trans (hYc i)
      _ = _ := by ring
  -- the law of the loop
  have hiter := RS.impl_loop (e := e) k b₀ c (walkStep baseRS o) body E Eout dE hdE dOut hdOut hcE hcOut ⊤ ⊤ ⊤
    hlawT (fun _ => by simp [ENNReal.top_mul]) (fun _ => le_top) hcost i₀
  refine ⟨fun G => ?_, ?_⟩
  · rw [walkRS, RS.den, tsum_work, hiter.1 G]
    rfl
  -- the cost of the loop
  have hloop := RS.loop_cost_le_xi (e := e) k b₀ c (walkStep baseRS o) body (fun _ => True)
    (fun _ _ _ _ => trivial) E Eout dE hdE dOut hdOut hcE hcOut _ _ hstep hov _ hovE hcost i₀ trivial
  replace hloop : (Rand.iter (E i₀) (loopBodyD k b₀ c ((walkStep baseRS o).den k b₀))).cost 0 ≤
      2 * (2 * Kb * (((b + 1) ^ cb * 2 ^ cb : ℕ) : ℝ≥0∞) + KWT k b m + 2 * KWQ k b m +
        2 * KWQ k b m * (1 + 2 ^ 53 * halfSum 53)) * ((huberWalk base C ((kn : ℚ) / kd) sz i₀).cost e + 1) := hloop
  have hinit : (condC k b₀ c (E i₀) : ℝ≥0∞) ≤
      3 * KWQ k b m * ((huberWalk base C ((kn : ℚ) / kd) sz i₀).cost e + 1) := by
    obtain ⟨hA1, hA2, hA3, hA4⟩ := hAs i₀
    have h1 := opc_walkEnc_le k b₀ b (hbA i₀) σin Cn Cd kn kd 0 hA1 hA2 hA3 hA4 (.inl i₀)
      (by simp only [walkPos]; have := hsi i₀; omega)
    have h2 : (condC k b₀ c (E i₀) : ℝ≥0∞) = 3 * (opc k (bitsE b₀ c (E i₀)) : ℝ≥0∞) := by
      unfold condC; simp only [c, LE.steps]; push_cast; ring
    have h3 : Y i₀ ≤ (huberWalk base C ((kn : ℚ) / kd) sz i₀).cost e + 1 :=
      le_trans (le_trans (le_trans le_add_self (le_of_eq (hbody i₀).symm)) (cost_iter_ge e i₀ body)) le_self_add
    rw [h2]
    calc 3 * (opc k (bitsE b₀ c (E i₀)) : ℝ≥0∞) ≤ 3 * (KWQ k b m * Y i₀) := by
          gcongr
          refine h1.trans ?_
          rw [zero_add, one_pow, Nat.cast_one, mul_one]
          gcongr
          exact hYA i₀
      _ ≤ 3 * (KWQ k b m * ((huberWalk base C ((kn : ℚ) / kd) sz i₀).cost e + 1)) := by gcongr
      _ = _ := by ring
  rw [walkRS, RS.den, Rand.cost_bind_work]
  simp only [pow_zero, mul_one]
  unfold KWalk
  generalize (huberWalk base C ((kn : ℚ) / kd) sz i₀).cost e = T at hinit hloop
  generalize KWQ k b m = q at hinit hloop
  generalize KWT k b m = t at hloop
  generalize 2 * Kb * (((b + 1) ^ cb * 2 ^ cb : ℕ) : ℝ≥0∞) = w at hloop
  calc (condC k b₀ c (E i₀) : ℝ≥0∞) + (Rand.iter (E i₀) (loopBodyD k b₀ c ((walkStep baseRS o).den k b₀))).cost 0
      ≤ 3 * q * (T + 1) + 2 * (w + t + 2 * q + 2 * q * (1 + 2 ^ 53 * halfSum 53)) * (T + 1) := add_le_add hinit hloop
    _ = _ := by ring


/-- **The law of Huber's walk loop**, from any position (only the base coin's law is needed). -/
theorem walkRS_law (k b₀ : ℕ) (baseRS : RS ab) (o : Fin ab) (σin : Fin ab → ℕ) (ho : σin o = 0)
    (base : Rand Bool)
    (hbase : ∀ b, ∀ H : (Fin ab → ℕ) → ℝ≥0∞, ∑' τ, (baseRS.den k b σin).dist τ * H τ =
      ∑' B, base.dist B * H (Function.update σin o B.toNat))
    (Cn Cd kn kd : ℕ) (hkd : 0 < kd) (hCd : 0 < Cd) (hCC : Cd ≤ Cn) (C : ℚ) (hC : (Cn : ℚ) / Cd = C)
    (hcop : Nat.Coprime Cn Cd) (sz i₀ : ℕ) (G : (Fin (22 + ab) → ℕ) → ℝ≥0∞) :
    ∑' σ, ((walkRS baseRS o).den k b₀ (Fin.append (walkH Cn Cd kn kd i₀ 1 0) σin)).dist σ * G σ =
      ∑' r, (huberWalk base C ((kn : ℚ) / kd) sz i₀).dist r * G (Fin.append (walkEnc Cn Cd kn kd (.inr r)) σin) := by
  classical
  let c : LE (22 + ab) := .var (hv ab 18)
  let body := walkBody base C ((kn : ℚ) / kd) sz
  let E : ℕ → Fin (22 + ab) → ℕ := fun i => Fin.append (walkH Cn Cd kn kd i 1 0) σin
  let Eout : Option ℕ → Fin (22 + ab) → ℕ := fun r => Fin.append (walkEnc Cn Cd kn kd (.inr r)) σin
  have hF : Sum.elim E Eout = fun x => Fin.append (walkEnc Cn Cd kn kd x) σin := by
    funext x; rcases x with i | r <;> rfl
  let dE : (Fin (22 + ab) → ℕ) → ℕ := fun σ => σ (hv ab 11)
  let dOut : (Fin (22 + ab) → ℕ) → Option ℕ := fun σ => if σ (hv ab 19) = 0 then none else some (σ (hv ab 11))
  have hdE : ∀ i, dE (E i) = i := fun i => by simp only [dE, E, append_hv, walkH, hs11]
  have hdOut : ∀ r, dOut (Eout r) = r := by
    intro r; rcases r with _ | i
    · simp only [dOut, Eout, append_hv, walkEnc, walkH, hs19]; simp
    · simp only [dOut, Eout, append_hv, walkEnc, walkH, hs19, hs11]; simp
  have hcE : ∀ i, c.eval (E i) ≠ 0 := fun i => by simp only [c, LE.eval, E, append_hv, walkH, hs18]; norm_num
  have hcOut : ∀ r, c.eval (Eout r) = 0 := by
    intro r; rcases r with _ | i <;> simp only [c, LE.eval, Eout, append_hv, walkEnc, walkH, hs18]
  have hlawT : ∀ i, Impl (Rand.bind ((walkStep baseRS o).den k b₀ (E i)) fun σ' =>
      Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ') (body i) (Sum.elim E Eout) ⊤ 0 := by
    intro i
    rw [hF]
    refine Impl.top_of_law fun G => ?_
    rw [tsum_bind]
    simp_rw [tsum_work, tsum_rpure]
    exact walkStep_law k b₀ baseRS o σin ho base hbase Cn Cd kn kd hkd hCd hCC C hC hcop sz i G
  have hcost : ∀ i, 1 ≤ (body i).cost 0 := by
    intro i
    simp only [body, walkBody]
    rw [Rand.cost_bind_work]
    exact le_trans (by norm_num) le_self_add
  have hiter := RS.impl_loop (e := 0) k b₀ c (walkStep baseRS o) body E Eout dE hdE dOut hdOut hcE hcOut ⊤ ⊤ ⊤
    hlawT (fun _ => by simp [ENNReal.top_mul]) (fun _ => le_top) hcost i₀
  rw [walkRS, RS.den, tsum_work, hiter.1 G]
  rfl

end Comp
end
end RM
end RegularSampling
