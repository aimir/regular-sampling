/-
  Certified numerics on the machine: safety and operation counts of the β* program `betaP` (`HLBeta`).

  Every value of the run is a natural number below `betaV P n = 2^Q · expB Q (2^{W+1}) N · (n + 1)`, where `n`
  bounds `m` and the degrees `y`: the iterates stay below `2^W` (`iterT_le`), the exponential's arguments below
  `2^{W+1}`, logistic values below `2^Q`. `betaP_HT` packages semantics (`betaP_exec`), safety and the
  operation count `O(T m² W N)` as a triple.
-/
import RegularSampling.Machine.RM.HLBeta
import RegularSampling.Machine.RM.HLTriple

namespace RegularSampling

namespace RM

namespace HL

open Num

/-! ### Bounds -/

theorem expFix_le_expB (Q z N : ℕ) : expFix Q z N ≤ expB Q z N := by
  unfold expFix expB
  calc ∑ i ∈ Finset.range N, expT Q z i ≤ ∑ _i ∈ Finset.range N, 2 ^ Q * (z + 1) ^ N :=
        Finset.sum_le_sum fun i hi => (expT_le_pow Q z i).trans (Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_left (Nat.le_succ z) i).trans
            (Nat.pow_le_pow_right (by omega) (Finset.mem_range.1 hi).le)))
    _ = N * (2 ^ Q * (z + 1) ^ N) := by simp
    _ ≤ 2 ^ Q * (z + 1) ^ N * (N + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)

theorem expB_mono {Q z z' N : ℕ} (h : z ≤ z') : expB Q z N ≤ expB Q z' N := by
  unfold expB; gcongr

theorem le_expB (Q z N : ℕ) (hN : 1 ≤ N) : z + 1 ≤ expB Q z N := by
  unfold expB
  calc z + 1 ≤ (z + 1) ^ N := Nat.le_self_pow (by omega) _
    _ ≤ 2 ^ Q * (z + 1) ^ N := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ 2 ^ Q * (z + 1) ^ N * (N + 1) := Nat.le_mul_of_pos_right _ (by omega)

theorem lamFix_le (Q Ec Es : ℕ) : lamFix Q Ec Es ≤ 2 ^ Q := by
  unfold lamFix
  rcases Nat.eq_zero_or_pos (Ec + Es) with h | h
  · rw [h, Nat.div_zero]; exact Nat.zero_le _
  · exact Nat.div_le_of_le_mul ((Nat.mul_le_mul_left _ (by omega : Es ≤ Ec + Es)).trans (le_of_eq (mul_comm _ _)))

theorem gtTerm_le (P : BP) {m : ℕ} (u : Fin m → ℕ) (j : Fin m) (v k : ℕ) : gtTerm P u j v k ≤ 2 ^ P.Q := by
  unfold gtTerm
  split_ifs
  · exact Nat.zero_le _
  · exact lamFix_le _ _ _
  · exact Nat.zero_le _

theorem one_le_expFix (Q z N : ℕ) (hN : 1 ≤ N) : 1 ≤ expFix Q z N := by
  unfold expFix
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have : expT Q z 0 = 2 ^ Q := rfl
  have h1 : 1 ≤ 2 ^ Q := Nat.one_le_two_pow
  omega

theorem abs_ite_lt {O : ℕ} (hO : 2 ≤ O) (p : Prop) [Decidable p] : |(if p then (1 : ℤ) else 0)| < O := by
  by_cases hp : p <;> simp [hp] <;> omega

theorem abs_natCast_lt {O v : ℕ} (h : v < O) : |(v : ℤ)| < O := by
  rw [Nat.abs_cast]; exact_mod_cast h

/-- The value bound of the β* program. -/
def betaV (P : BP) (n : ℕ) : ℕ := 2 ^ P.Q * expB P.Q (2 ^ (P.W + 1)) P.N * (n + 1)

/-- Side conditions of the β* program: parameters, sizes and the offset. -/
structure BetaOK (P : BP) (m n O L : ℕ) : Prop where
  hLq : P.Lq ≤ 2 ^ P.W
  hN1 : 1 ≤ P.N
  hn : 1 ≤ n
  hmn : m ≤ n
  hmL : m ≤ L
  hO : betaV P n < O

namespace BetaOK

variable {P : BP} {m n O L : ℕ} (B : BetaOK P m n O L)
include B

theorem expB_le : expB P.Q (2 ^ (P.W + 1)) P.N ≤ betaV P n := by
  unfold betaV
  calc expB P.Q (2 ^ (P.W + 1)) P.N ≤ 2 ^ P.Q * expB P.Q (2 ^ (P.W + 1)) P.N := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)

theorem two_expB_le : 2 * expB P.Q (2 ^ (P.W + 1)) P.N ≤ betaV P n := by
  unfold betaV
  have h1 : 1 ≤ 2 ^ P.Q := Nat.one_le_two_pow
  have h3 := B.hn
  calc 2 * expB P.Q (2 ^ (P.W + 1)) P.N ≤ expB P.Q (2 ^ (P.W + 1)) P.N * (n + 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    _ ≤ 2 ^ P.Q * expB P.Q (2 ^ (P.W + 1)) P.N * (n + 1) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))

theorem Q_expB_le : 2 ^ P.Q * expB P.Q (2 ^ (P.W + 1)) P.N ≤ betaV P n := by
  unfold betaV; exact Nat.le_mul_of_pos_right _ (by omega)

theorem pW1_lt : 2 ^ (P.W + 1) < O := by
  have := le_expB P.Q (2 ^ (P.W + 1)) P.N B.hN1
  have := B.expB_le; have := B.hO; omega

theorem Qn_lt : 2 ^ P.Q * (n + 1) < O := by
  have h := B.hO
  unfold betaV at h
  have h2 : 1 ≤ expB P.Q (2 ^ (P.W + 1)) P.N := (Nat.le_add_left 1 _).trans (le_expB P.Q (2 ^ (P.W + 1)) P.N B.hN1)
  have : 2 ^ P.Q * (n + 1) ≤ 2 ^ P.Q * expB P.Q (2 ^ (P.W + 1)) P.N * (n + 1) := by
    rw [mul_comm (2 ^ P.Q) (expB _ _ _), mul_assoc]; exact Nat.le_mul_of_pos_left _ h2
  omega

theorem expFix_lt {z : ℕ} (hz : z ≤ 2 ^ (P.W + 1)) : expFix P.Q z P.N < O :=
  ((expFix_le_expB _ _ _).trans ((expB_mono hz).trans B.expB_le)).trans_lt B.hO

theorem O1 : 1 ≤ O := by have := B.pW1_lt; have : 1 ≤ 2 ^ (P.W + 1) := Nat.one_le_two_pow; omega

theorem O2 : 2 ≤ O := by
  have := B.pW1_lt
  have : 2 ≤ 2 ^ (P.W + 1) := by
    rw [pow_succ]; have : 1 ≤ 2 ^ P.W := Nat.one_le_two_pow; omega
  omega

end BetaOK

/-! ### The exponential block -/

theorem expBlk_safe {O L Q z N : ℕ} (σ : St 24 3) (h19 : σ.s 19 = z) (h1 : σ.s 1 = 2 ^ Q) (h2 : σ.s 2 = N)
    (hB : expB Q z N < O) : expBlk.Safe O L σ := by
  unfold expBlk
  rw [safe_rename fE_inj gE_inj]
  exact expP_safe Q z N O L _ h19 h1 h2 hB

theorem expBlk_steps {L Q z N : ℕ} (σ : St 24 3) (h19 : σ.s 19 = z) (h1 : σ.s 1 = 2 ^ Q) (h2 : σ.s 2 = N) :
    expBlk.steps L σ ≤ 180 + N * 412 := by
  unfold expBlk
  rw [steps_rename fE_inj gE_inj]
  exact expP_steps Q z N L _ h19 h1 h2

theorem expP_steps' (L N : ℕ) (σ : St 7 0) (h2 : σ.s 2 = N) : expP.steps L σ ≤ 180 + N * 412 := by
  have := steps_loop_le L 5 (.v 2) expBody
    ((HS.seq (.op 3 .add (.v 1) (.c 0)) (.op 4 .add (.c 0) (.c 0)) : HS 7 0).exec σ) (fun _ _ => True) trivial
    (fun _ _ _ _ => trivial) 400 (fun j τ _ _ => by simp [expBody, HS.steps])
  rw [expP_N 0 0 N σ h2] at this
  show 80 + (80 + HS.steps L (HS.loop 5 (.v 2) expBody)
    ((HS.seq (.op 3 .add (.v 1) (.c 0)) (.op 4 .add (.c 0) (.c 0)) : HS 7 0).exec σ)) ≤ _
  omega

theorem expBlk_steps' (L N : ℕ) (σ : St 24 3) (h2 : σ.s 2 = N) : expBlk.steps L σ ≤ 180 + N * 412 := by
  unfold expBlk
  rw [steps_rename fE_inj gE_inj]
  exact expP_steps' L N _ h2

/-! ### The comparator sum -/

theorem gtBody_safe {O L n : ℕ} (P : BP) {m : ℕ} (u : Fin m → ℕ) (j : Fin m) (v : ℕ) (B : BetaOK P m n O L)
    (hu : ∀ i, u i ≤ 2 ^ P.W) (hv : v ≤ 2 ^ P.W) (τ : St 24 3) (hg : Good O L τ) (h : GtIn P u j v τ)
    (k : ℕ) (hk : k < m) (h11 : τ.s 11 = k) (acc : ℕ) (h15 : τ.s 15 = acc) (hacc : acc ≤ k * 2 ^ P.Q) :
    gtBody.Safe O L τ ∧ |(gtBody.exec τ).s 11 + 1| < O := by
  have hO1 := B.O1
  have hO2 := B.O2
  have hQn := B.Qn_lt
  have hkn : k + 1 ≤ n := by have := B.hmn; omega
  refine ⟨?_, ?_⟩
  swap
  · rw [exec_s_frame 11 gtBody τ (by decide), h11]
    have : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [this]
    refine abs_natCast_lt ?_
    have : k + 1 ≤ 2 ^ P.Q * (n + 1) := by
      have : 1 ≤ 2 ^ P.Q := Nat.one_le_two_pow
      nlinarith
    omega
  unfold gtBody
  refine safe_seqG hO1 hg (safe_opG hg 18 .eq trivial trivial ?_ (fun h => absurd h not_divmod_eq)) fun hg1 => ?_
  · simp only [Arg.eval_v, Op.f]
    exact abs_ite_lt hO2 _
  refine safe_iteG hg1 trivial ?_
  have e18 : ((HS.op 18 .eq (.v 11) (.v 9) : HS 24 3).exec τ).s 18 = if (k : ℤ) = ((j : ℕ) : ℤ) then 1 else 0 := by
    simp [setS, h11, h.hj, Op.f]
  by_cases hkj : (k : ℤ) = ((j : ℕ) : ℤ)
  · rw [if_pos (by simp only [Arg.eval_v, e18, if_pos hkj]; norm_num)]; trivial
  rw [if_neg (by simp only [Arg.eval_v, e18, if_neg hkj, ne_eq, not_not])]
  set τ1 := (HS.op 18 .eq (.v 11) (.v 9) : HS 24 3).exec τ with hτ1
  have t11 : τ1.s 11 = k := by simp [τ1, setS, Function.update_apply, h11]
  have hin1 : GtIn P u j v τ1 := h.of_frame (by simp [τ1, setS, Function.update_apply])
    (by simp [τ1, setS, Function.update_apply]) (by simp [τ1, setS, Function.update_apply])
    (by simp [τ1, setS, Function.update_apply]) (by simp [τ1, setS, Function.update_apply])
    (by simp [τ1, setS, Function.update_apply]) rfl
  have t15 : τ1.s 15 = acc := by simp [τ1, setS, Function.update_apply, h15]
  refine safe_seqG hO1 hg1 (safe_getG hg1 17 1 trivial (by simp [t11]) (by
    simp only [Arg.eval_v, t11]; have := B.hmL; omega)) fun hg2 => ?_
  set τ2 := (HS.get 17 1 (.v 11) : HS 24 3).exec τ1 with hτ2
  have g17 : τ2.s 17 = u ⟨k, hk⟩ := by simp [τ2, setS, Function.update_apply, t11, hin1.hu k hk]
  have g14 : τ2.s 14 = v := by simp [τ2, setS, Function.update_apply, hin1.hv]
  have g15 : τ2.s 15 = acc := by simp [τ2, setS, Function.update_apply, t15]
  have g1 : τ2.s 1 = 2 ^ P.Q := by simp [τ2, setS, Function.update_apply, hin1.hQ]
  have g2 : τ2.s 2 = P.N := by simp [τ2, setS, Function.update_apply, hin1.hN]
  have g5 : τ2.s 5 = eC P := by simp [τ2, setS, Function.update_apply, hin1.hC]
  have hz : v + u ⟨k, hk⟩ ≤ 2 ^ (P.W + 1) := by have := hu ⟨k, hk⟩; rw [pow_succ]; omega
  refine safe_seqG hO1 hg2 (safe_opG hg2 19 .add trivial trivial ?_ (fun h => absurd h not_divmod_add))
    fun hg3 => ?_
  · simp only [Arg.eval_v, Op.f, g14, g17]
    have hlt : v + u ⟨k, hk⟩ < O := by have := B.pW1_lt; omega
    rw [show ((v : ℤ) + (u ⟨k, hk⟩ : ℤ)) = ((v + u ⟨k, hk⟩ : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt hlt
  set τ3 := (HS.op 19 .add (.v 14) (.v 17) : HS 24 3).exec τ2 with hτ3
  have s19 : τ3.s 19 = (v + u ⟨k, hk⟩ : ℕ) := by simp [τ3, setS, Op.f, g14, g17]
  have s1 : τ3.s 1 = 2 ^ P.Q := by simp [τ3, setS, Function.update_apply, g1]
  have s2 : τ3.s 2 = P.N := by simp [τ3, setS, Function.update_apply, g2]
  have hB3 : expB P.Q (v + u ⟨k, hk⟩) P.N < O := ((expB_mono hz).trans B.expB_le).trans_lt B.hO
  refine safe_seqG hO1 hg3 (expBlk_safe τ3 s19 s1 s2 hB3) fun hg4 => ?_
  have hE := expBlk_exec P.Q (v + u ⟨k, hk⟩) P.N τ3 s19 s1 s2
  set τ4 := expBlk.exec τ3 with hτ4
  have f15 : τ4.s 15 = acc := by
    rw [exec_s_frame 15 expBlk τ3 (by decide)]; simp [τ3, setS, Function.update_apply, g15]
  have f1 : τ4.s 1 = 2 ^ P.Q := by rw [exec_s_frame 1 expBlk τ3 (by decide)]; exact s1
  have f5 : τ4.s 5 = eC P := by
    rw [exec_s_frame 5 expBlk τ3 (by decide)]; simp [τ3, setS, Function.update_apply, g5]
  set w := expFix P.Q (v + u ⟨k, hk⟩) P.N
  have hwB : w ≤ expB P.Q (2 ^ (P.W + 1)) P.N := (expFix_le_expB _ _ _).trans (expB_mono hz)
  have hCB : eC P ≤ expB P.Q (2 ^ (P.W + 1)) P.N := by
    unfold eC
    refine (expFix_le_expB _ _ _).trans (expB_mono ?_)
    have := B.hLq; rw [pow_succ]; omega
  have hC1 : 1 ≤ eC P := one_le_expFix _ _ _ B.hN1
  refine safe_seqG hO1 hg4 (safe_opG hg4 17 .mul trivial trivial ?_ (fun h => absurd h not_divmod_mul))
    fun hg5 => ?_
  · simp only [Arg.eval_v, Op.f, f1, hE]
    have : ((2 : ℤ) ^ P.Q * (w : ℤ)) = ((2 ^ P.Q * w : ℕ) : ℤ) := by push_cast; rfl
    rw [this]
    exact abs_natCast_lt ((Nat.mul_le_mul_left _ hwB).trans B.Q_expB_le |>.trans_lt B.hO)
  set τ5 := (HS.op 17 .mul (.v 1) (.v 21) : HS 24 3).exec τ4 with hτ5
  have u17 : τ5.s 17 = ((2 ^ P.Q * w : ℕ) : ℤ) := by simp [τ5, setS, Op.f, f1, hE]
  have u21 : τ5.s 21 = w := by simp [τ5, setS, Function.update_apply, hE]
  have u5 : τ5.s 5 = eC P := by simp [τ5, setS, Function.update_apply, f5]
  have u15 : τ5.s 15 = acc := by simp [τ5, setS, Function.update_apply, f15]
  refine safe_seqG hO1 hg5 (safe_opG hg5 20 .add trivial trivial ?_ (fun h => absurd h not_divmod_add))
    fun hg6 => ?_
  · simp only [Arg.eval_v, Op.f, u5, u21]
    have := B.two_expB_le
    have hlt : eC P + w < O := by have := B.hO; omega
    rw [show ((eC P : ℤ) + (w : ℤ)) = ((eC P + w : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt hlt
  set τ6 := (HS.op 20 .add (.v 5) (.v 21) : HS 24 3).exec τ5 with hτ6
  have v17 : τ6.s 17 = ((2 ^ P.Q * w : ℕ) : ℤ) := by simp [τ6, setS, Function.update_apply, u17]
  have v20 : τ6.s 20 = ((eC P + w : ℕ) : ℤ) := by simp [τ6, setS, Op.f, u5, u21]
  have v15 : τ6.s 15 = acc := by simp [τ6, setS, Function.update_apply, u15]
  have hdiv : (((2 ^ P.Q * w : ℕ) : ℤ) / ((eC P + w : ℕ) : ℤ)) = ((lamFix P.Q (eC P) w : ℕ) : ℤ) := by
    unfold lamFix; rw [Int.natCast_div]
  refine safe_seqG hO1 hg6 (safe_opG hg6 17 .div trivial trivial ?_ (fun _ => ?_)) fun hg7 => ?_
  · simp only [Arg.eval_v, Op.f]
    rw [v17, v20, hdiv]
    have h1 : 2 ^ P.Q ≤ 2 ^ P.Q * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
    exact abs_natCast_lt ((lamFix_le _ _ _).trans_lt (by omega))
  · simp only [Arg.eval_v]; rw [v20]; exact_mod_cast (by omega : 0 < eC P + w)
  set τ7 := (HS.op 17 .div (.v 17) (.v 20) : HS 24 3).exec τ6 with hτ7
  have w17 : τ7.s 17 = ((lamFix P.Q (eC P) w : ℕ) : ℤ) := by
    simp only [τ7, exec_op, Arg.eval_v, Op.f, setS_s_self]; rw [v17, v20, hdiv]
  have w15 : τ7.s 15 = acc := by simp [τ7, setS, Function.update_apply, v15]
  refine safe_opG hg7 15 .add trivial trivial ?_ (fun h => absurd h not_divmod_add)
  simp only [Arg.eval_v, Op.f]
  rw [w15, w17]
  have hl := lamFix_le P.Q (eC P) w
  have : acc + lamFix P.Q (eC P) w ≤ 2 ^ P.Q * (n + 1) := by
    have : acc + lamFix P.Q (eC P) w ≤ (k + 1) * 2 ^ P.Q := by rw [add_mul, one_mul]; omega
    calc _ ≤ (k + 1) * 2 ^ P.Q := this
      _ ≤ (n + 1) * 2 ^ P.Q := Nat.mul_le_mul_right _ (by omega)
      _ = _ := mul_comm _ _
  rw [show ((acc : ℤ) + (lamFix P.Q (eC P) w : ℤ)) = ((acc + lamFix P.Q (eC P) w : ℕ) : ℤ) by push_cast; rfl]
  exact abs_natCast_lt (by omega)

theorem gtBody_steps (L : ℕ) (P : BP) (τ : St 24 3) (h2 : τ.s 2 = P.N) :
    gtBody.steps L τ ≤ 800 + 12 * L + 412 * P.N := by
  set τ1 := (HS.op 18 .eq (.v 11) (.v 9) : HS 24 3).exec τ with hτ1
  set τ2 := (HS.get 17 1 (.v 11) : HS 24 3).exec τ1 with hτ2
  set τ3 := (HS.op 19 .add (.v 14) (.v 17) : HS 24 3).exec τ2 with hτ3
  have hb := expBlk_steps' L P.N τ3 (by simp [τ3, τ2, τ1, setS, Function.update_apply, h2])
  show 80 + (30 + if (Arg.v 18 : Arg 24).eval τ1.s ≠ 0 then 1 else (100 + 12 * L) + (80 + (expBlk.steps L τ3 +
    (80 + (80 + (80 + 80)))))) ≤ _
  split_ifs <;> omega

/-- The invariant of the comparator loop, with the bound of the partial sum. -/
theorem gtP_safe {O L n : ℕ} (P : BP) {m : ℕ} (u : Fin m → ℕ) (j : Fin m) (v : ℕ) (B : BetaOK P m n O L)
    (hu : ∀ i, u i ≤ 2 ^ P.W) (hv : v ≤ 2 ^ P.W) (σ : St 24 3) (hg : Good O L σ) (h : GtIn P u j v σ) :
    gtP.Safe O L σ := by
  have hO1 := B.O1
  have hO2 := B.O2
  refine safe_seqG hO1 hg (safe_opG hg 15 .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega)) ?_
    (fun h => absurd h not_divmod_add)) fun hg1 => ?_
  · simp [Op.f]; omega
  set σ1 := (HS.op 15 .add (.c 0) (.c 0) : HS 24 3).exec σ with hσ1
  have h1 : GtIn P u j v σ1 := h.of_frame (by simp [σ1, setS, Function.update_apply])
    (by simp [σ1, setS, Function.update_apply]) (by simp [σ1, setS, Function.update_apply])
    (by simp [σ1, setS, Function.update_apply]) (by simp [σ1, setS, Function.update_apply])
    (by simp [σ1, setS, Function.update_apply]) rfl
  have hN : ((Arg.v 0 : Arg 24).eval (setS σ1 11 0).s).toNat = m := by
    simp [setS, Function.update_apply, h1.hm]
  have h0 : GtInv P u j v 0 (setS σ1 11 0) := by
    refine ⟨h1.of_frame (by simp [setS, Function.update_apply]) (by simp [setS, Function.update_apply])
      (by simp [setS, Function.update_apply]) (by simp [setS, Function.update_apply])
      (by simp [setS, Function.update_apply]) (by simp [setS, Function.update_apply]) rfl, by simp, ?_⟩
    simp [σ1, setS, Function.update_apply, Op.f]
  refine safe_loopG hO1 11 (.v 0) gtBody σ1 hg1 (GtInv P u j v) h0 (fun k τ hk hτ => ?_) ?_ (fun k τ hk hτ hgτ => ?_)
  · exact gtInv_step P u j v k τ (by rw [hN] at hk; exact hk) hτ
  · simp only [Arg.eval_v, setS, Function.update_apply, h1.hm]
    simp only [show (0 : Fin 24) ≠ 11 by decide, if_false, h1.hm]
    have := B.hmn
    have := B.Qn_lt
    have : n + 1 ≤ 2 ^ P.Q * (n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact abs_natCast_lt (by omega)
  · rw [hN] at hk
    obtain ⟨hin, h11, h15⟩ := hτ
    have hsum : ∑ i ∈ Finset.range k, (gtTerm P u j v i : ℤ) = ((∑ i ∈ Finset.range k, gtTerm P u j v i : ℕ) : ℤ) := by
      push_cast; rfl
    have hle : ∑ i ∈ Finset.range k, gtTerm P u j v i ≤ k * 2 ^ P.Q := by
      calc ∑ i ∈ Finset.range k, gtTerm P u j v i ≤ ∑ _i ∈ Finset.range k, 2 ^ P.Q :=
            Finset.sum_le_sum fun i _ => gtTerm_le P u j v i
        _ = k * 2 ^ P.Q := by simp
    exact gtBody_safe P u j v B hu hv τ hgτ hin k hk h11 _ (h15.trans hsum) hle

theorem gtP_steps (L : ℕ) (P : BP) {m : ℕ} (u : Fin m → ℕ) (j : Fin m) (v : ℕ) (σ : St 24 3)
    (h : GtIn P u j v σ) : gtP.steps L σ ≤ 100 + m * (812 + 12 * L + 412 * P.N) := by
  set σ1 := (HS.op 15 .add (.c 0) (.c 0) : HS 24 3).exec σ with hσ1
  have h1 : GtIn P u j v σ1 := h.of_frame (by simp [σ1, setS, Function.update_apply])
    (by simp [σ1, setS, Function.update_apply]) (by simp [σ1, setS, Function.update_apply])
    (by simp [σ1, setS, Function.update_apply]) (by simp [σ1, setS, Function.update_apply])
    (by simp [σ1, setS, Function.update_apply]) rfl
  have hN : ((Arg.v 0 : Arg 24).eval (setS σ1 11 0).s).toNat = m := by
    simp [setS, Function.update_apply, h1.hm]
  have h0 : GtInv P u j v 0 (setS σ1 11 0) := by
    refine ⟨h1.of_frame (by simp [setS, Function.update_apply]) (by simp [setS, Function.update_apply])
      (by simp [setS, Function.update_apply]) (by simp [setS, Function.update_apply])
      (by simp [setS, Function.update_apply]) (by simp [setS, Function.update_apply]) rfl, by simp, ?_⟩
    simp [σ1, setS, Function.update_apply, Op.f]
  have := steps_loop_le L 11 (.v 0) gtBody σ1 (GtInv P u j v) h0
    (fun k τ hk hτ => gtInv_step P u j v k τ (by rw [hN] at hk; exact hk) hτ) (800 + 12 * L + 412 * P.N)
    (fun k τ _ hτ => gtBody_steps L P τ hτ.1.hN)
  rw [hN] at this
  show 80 + HS.steps L (HS.loop 11 (.v 0) gtBody) σ1 ≤ _
  nlinarith

/-! ### Bisection -/

theorem bis_sum_le (cmp : ℕ → Bool) (X : ℕ) :
    ∀ r (p : ℕ × ℕ), p.1 + p.2 ≤ X → ((bisStep cmp)^[r] p).1 + ((bisStep cmp)^[r] p).2 ≤ X
  | 0, _, h => h
  | r + 1, p, h => by
    rw [Function.iterate_succ_apply]
    refine bis_sum_le cmp X r _ ?_
    unfold bisStep; split_ifs <;> simp <;> omega

theorem bisBody_safe {O L n : ℕ} (P : BP) {m : ℕ} (y u : Fin m → ℕ) (j : Fin m) (B : BetaOK P m n O L)
    (hu : ∀ i, u i ≤ 2 ^ P.W) (r : ℕ) (hr : r < P.W) (τ : St 24 3) (hg : Good O L τ)
    (h : BisInv P y u j r τ) : bisBody.Safe O L τ ∧ |(bisBody.exec τ).s 10 + 1| < O := by
  have hO1 := B.O1
  have hO2 := B.O2
  have hW := B.pW1_lt
  have hWW : P.W + 1 ≤ 2 ^ (P.W + 1) := Nat.lt_two_pow_self.le
  have hpW : 2 ^ (P.W + 1) = 2 * 2 ^ P.W := by rw [pow_succ]; ring
  obtain ⟨hin, h10, h12, h13⟩ := h
  set lo := ((bisStep (cmpT P y u j))^[r] (0, 2 ^ P.W)).1 with hlo
  set hh := ((bisStep (cmpT P y u j))^[r] (0, 2 ^ P.W)).2 with hhh
  have hsum : lo + hh ≤ 2 ^ P.W := bis_sum_le _ _ r (0, 2 ^ P.W) (by simp)
  refine ⟨?_, ?_⟩
  swap
  · rw [exec_s_frame 10 bisBody τ (by decide), h10]
    rw [show ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt (by omega)
  unfold bisBody
  refine safe_seqG hO1 hg (safe_opG hg 13 .div trivial (Arg.ok_c (by simp; omega)) ?_ (fun _ => by simp))
    fun hg1 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, h13]
    rw [show ((hh : ℤ) / 2) = ((hh / 2 : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt (by omega)
  set τ1 := (HS.op 13 .div (.v 13) (.c 2) : HS 24 3).exec τ with hτ1
  have t12 : τ1.s 12 = lo := by simp [τ1, setS, Function.update_apply, h12]
  have t13 : τ1.s 13 = (hh / 2 : ℕ) := by simp [τ1, setS, Op.f, h13]
  refine safe_seqG hO1 hg1 (safe_opG hg1 14 .add trivial trivial ?_ (fun h => absurd h not_divmod_add))
    fun hg2 => ?_
  · simp only [Arg.eval_v, Op.f, t12, t13]
    rw [show ((lo : ℤ) + ((hh / 2 : ℕ) : ℤ)) = ((lo + hh / 2 : ℕ) : ℤ) by push_cast; rfl]
    exact abs_natCast_lt (by omega)
  set τ2 := (HS.op 14 .add (.v 12) (.v 13) : HS 24 3).exec τ1 with hτ2
  have e14 : τ2.s 14 = (lo + hh / 2 : ℕ) := by simp [τ2, setS, Op.f, t12, t13]
  have hin2 : BisIn P y u j τ2 := hin.of_frame (fun x hx => by
    fin_cases hx <;> simp [τ2, τ1, setS, Function.update_apply]) rfl
  refine safe_seqG hO1 hg2 (gtP_safe P u j (lo + hh / 2) B hu (by omega) τ2 hg2 (hin2.gt _ e14)) fun hg3 => ?_
  set τ3 := gtP.exec τ2 with hτ3
  have g14 : τ3.s 14 = (lo + hh / 2 : ℕ) := (exec_s_frame 14 gtP τ2 (by decide)).trans e14
  refine safe_seqG hO1 hg3 (safe_opG hg3 18 .lt trivial trivial (abs_ite_lt hO2 _)
    (fun h => absurd h not_divmod_lt)) fun hg4 => ?_
  set τ4 := (HS.op 18 .lt (.v 15) (.v 16) : HS 24 3).exec τ3 with hτ4
  have u14 : τ4.s 14 = (lo + hh / 2 : ℕ) := by simp [τ4, setS, Function.update_apply, g14]
  refine safe_iteG hg4 trivial ?_
  split_ifs
  · refine safe_opG hg4 12 .add trivial (Arg.ok_c (by simp; omega)) ?_ (fun h => absurd h not_divmod_add)
    simp only [Arg.eval_v, Arg.eval_c, Op.f, u14, add_zero]
    exact abs_natCast_lt (by omega)
  · trivial

theorem bisBody_steps (L : ℕ) (P : BP) {m : ℕ} (y u : Fin m → ℕ) (j : Fin m) (r : ℕ) (τ : St 24 3)
    (h : BisInv P y u j r τ) : bisBody.steps L τ ≤ 400 + (100 + m * (812 + 12 * L + 412 * P.N)) := by
  obtain ⟨hin, h10, h12, h13⟩ := h
  set τ1 := (HS.op 13 .div (.v 13) (.c 2) : HS 24 3).exec τ with hτ1
  set τ2 := (HS.op 14 .add (.v 12) (.v 13) : HS 24 3).exec τ1 with hτ2
  have hin2 : BisIn P y u j τ2 := hin.of_frame (fun x hx => by
    fin_cases hx <;> simp [τ2, τ1, setS, Function.update_apply]) rfl
  have hg := gtP_steps L P u j _ τ2 (hin2.gt (τ2.s 14).toNat (by
    simp [τ2, τ1, setS, Op.f, h12, h13]; omega))
  set τ3 := gtP.exec τ2
  set τ4 := (HS.op 18 .lt (.v 15) (.v 16) : HS 24 3).exec τ3
  show 80 + (80 + (gtP.steps L τ2 + (80 + (30 + if (Arg.v 18 : Arg 24).eval τ4.s ≠ 0 then 80 else 1)))) ≤ _
  split_ifs <;> omega

theorem bisP_init (P : BP) {m : ℕ} (y u : Fin m → ℕ) (j : Fin m) (σ : St 24 3) (h : BisIn P y u j σ) :
    BisInv P y u j 0 (setS ((HS.op 13 .add (.v 4) (.c 0) : HS 24 3).exec ((HS.op 12 .add (.c 0) (.c 0) : HS 24 3).exec σ))
      10 0) ∧ ((Arg.v 3 : Arg 24).eval (setS ((HS.op 13 .add (.v 4) (.c 0) : HS 24 3).exec
        ((HS.op 12 .add (.c 0) (.c 0) : HS 24 3).exec σ)) 10 0).s).toNat = P.W := by
  set σ1 := (HS.op 13 .add (.v 4) (.c 0) : HS 24 3).exec ((HS.op 12 .add (.c 0) (.c 0) : HS 24 3).exec σ)
  have h1 : BisIn P y u j σ1 := h.of_frame (fun x hx => by
    fin_cases hx <;> simp [σ1, setS, Function.update_apply]) rfl
  refine ⟨⟨h1.of_frame (fun x hx => by fin_cases hx <;> simp [setS, Function.update_apply]) rfl, by simp, ?_, ?_⟩, ?_⟩
  · simp [σ1, setS, Function.update_apply, Op.f]
  · simp [σ1, setS, Function.update_apply, Op.f, h.hH]
  · simp [setS, Function.update_apply, h1.hW]

theorem bisP_safe {O L n : ℕ} (P : BP) {m : ℕ} (y u : Fin m → ℕ) (j : Fin m) (B : BetaOK P m n O L)
    (hu : ∀ i, u i ≤ 2 ^ P.W) (σ : St 24 3) (hg : Good O L σ) (h : BisIn P y u j σ) : bisP.Safe O L σ := by
  have hO1 := B.O1
  have hO2 := B.O2
  have hW := B.pW1_lt
  have hWW : P.W + 1 ≤ 2 ^ (P.W + 1) := Nat.lt_two_pow_self.le
  have hpW : 2 ^ (P.W + 1) = 2 * 2 ^ P.W := by rw [pow_succ]; ring
  refine safe_seqG hO1 hg (safe_opG hg 12 .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega))
    (by simp [Op.f]; omega) (fun h => absurd h not_divmod_add)) fun hg1 => ?_
  refine safe_seqG hO1 hg1 (safe_opG hg1 13 .add trivial (Arg.ok_c (by simp; omega)) ?_
    (fun h => absurd h not_divmod_add)) fun hg2 => ?_
  · simp only [Arg.eval_v, Arg.eval_c, Op.f, add_zero]
    rw [show ((HS.op 12 .add (.c 0) (.c 0) : HS 24 3).exec σ).s 4 = ((2 ^ P.W : ℕ) : ℤ) by
      simp [setS, Function.update_apply, h.hH]]
    exact abs_natCast_lt (by omega)
  obtain ⟨h0, hN⟩ := bisP_init P y u j σ h
  refine safe_loopG hO1 10 (.v 3) bisBody _ hg2 (BisInv P y u j) h0
    (fun r τ _ hτ => bisBody_exec P y u j r τ hτ) ?_ (fun r τ hr hτ hgτ => ?_)
  · rw [← Int.toNat_of_nonneg (show (0 : ℤ) ≤ (Arg.v 3 : Arg 24).eval _ by
      simp [setS, Function.update_apply, h.hW]), hN]
    exact abs_natCast_lt (by omega)
  · rw [hN] at hr
    exact bisBody_safe P y u j B hu r hr τ hgτ hτ

theorem bisP_steps (L : ℕ) (P : BP) {m : ℕ} (y u : Fin m → ℕ) (j : Fin m) (σ : St 24 3) (h : BisIn P y u j σ) :
    bisP.steps L σ ≤ 180 + P.W * (412 + (100 + m * (812 + 12 * L + 412 * P.N))) := by
  obtain ⟨h0, hN⟩ := bisP_init P y u j σ h
  have := steps_loop_le L 10 (.v 3) bisBody _ (BisInv P y u j) h0
    (fun r τ _ hτ => bisBody_exec P y u j r τ hτ) _ (fun r τ _ hτ => bisBody_steps L P y u j r τ hτ)
  rw [hN] at this
  show 80 + (80 + HS.steps L (HS.loop 10 (.v 3) bisBody) _) ≤ _
  nlinarith


end HL

end RM

end RegularSampling
