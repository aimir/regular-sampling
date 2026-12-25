/-
  M5, random LOOP components: the cost of one phase of Huber's factory.

  A phase step followed by the phase loop's test is bounded per outcome of the walk: the deterministic blocks,
  Euclid's runs and tests cost `poly(size of the state)` operations, paid by the walk's inflated geometric draw
  (when the walk returns `none`) or by the coin `R`, inflated by `s.size + log₂ j` (when it exits at `j`).
-/
import RegularSampling.Machine.RM.RSHuberPhase

namespace RegularSampling
namespace RM
open scoped ENNReal
open RegularSampling.Rand
noncomputable section
namespace Comp

/-! ### Costs of programs followed by a loop test -/

theorem cost_bind_bind {α β γ : Type} (e : ℕ) (X : Rand α) (f : α → Rand β) (g : β → Rand γ) :
    (Rand.bind (Rand.bind X f) g).cost e = (Rand.bind X fun x => Rand.bind (f x) g).cost e := by
  rw [cost_bind, cost_bind, cost_bind, tsum_bind]
  simp_rw [cost_bind]
  rw [add_assoc, ← ENNReal.tsum_add]
  congr 1
  refine tsum_congr fun x => ?_
  rw [mul_add]

variable {ab : ℕ}

/-- A program followed by the loop test `c`. -/
def withTest (k b₀ : ℕ) (c : LE (22 + PR + ab)) (P : RS (22 + PR + ab)) (τ : Fin (22 + PR + ab) → ℕ) :
    Rand (Fin (22 + PR + ab) → ℕ) :=
  Rand.bind (P.den k b₀ τ) fun σ' => Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ'

section WithTest
variable (k b₀ : ℕ) (c : LE (22 + PR + ab))

theorem cost_test (σ' : Fin (22 + PR + ab) → ℕ) :
    (Rand.bind (Rand.work (condC k b₀ c σ') 0) fun _ => Rand.pure σ').cost 0 = (condC k b₀ c σ' : ℝ≥0∞) := by
  rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_pure]; simp

theorem withTest_seq (P Q : RS (22 + PR + ab)) (τ : Fin (22 + PR + ab) → ℕ) :
    (withTest k b₀ c (.seq P Q) τ).cost 0 =
      (P.den k b₀ τ).cost 0 + ∑' x, (P.den k b₀ τ).dist x * (withTest k b₀ c Q x).cost 0 := by
  rw [withTest, RS.den, cost_bind_bind, cost_bind]
  rfl

theorem withTest_ite (c' : LE (22 + PR + ab)) (P Q : RS (22 + PR + ab)) (τ : Fin (22 + PR + ab) → ℕ) :
    (withTest k b₀ c (.ite c' P Q) τ).cost 0 =
      ((condC k b₀ c' τ + 2 * opc k (bitsE b₀ c' τ) : ℕ) : ℝ≥0∞) +
        if c'.eval τ ≠ 0 then (withTest k b₀ c P τ).cost 0 else (withTest k b₀ c Q τ).cost 0 := by
  rw [withTest, RS.den, cost_bind_bind, Rand.cost_bind_work]
  simp only [pow_zero, mul_one]
  split_ifs <;> rfl

theorem withTest_detR (s : LS (22 + PR)) (r : Fin (22 + PR) → ℕ) (σ : Fin ab → ℕ) :
    (withTest k b₀ c (detR s) (Fin.append r σ)).cost 0 =
      ((detR s).den k b₀ (Fin.append r σ)).cost 0 + (condC k b₀ c (Fin.append (s.exec r) σ) : ℝ≥0∞) := by
  rw [withTest, cost_bind]
  have hd : ∀ G : (Fin (22 + PR + ab) → ℕ) → ℝ≥0∞, ∑' x, ((detR s).den k b₀ (Fin.append r σ)).dist x * G x =
      G (Fin.append (s.exec r) σ) := law_detR k b₀ σ s r
  rw [hd (fun x => (Rand.bind (Rand.work (condC k b₀ c x) 0) fun _ => Rand.pure x).cost 0), cost_test]

end WithTest

/-! ### Sizes of the records -/

section Sizes

theorem size_append_le {m n : ℕ} (r : Fin m → ℕ) (σ : Fin n → ℕ) (M : ℕ) (hr : ∀ j, Nat.size (r j) ≤ M)
    (hσ : msz σ ≤ M) : ∀ j, Nat.size (Fin.append r σ j) ≤ M := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; exact hr i
  · simp only [Fin.append_right]; exact (size_le_msz σ i).trans hσ

theorem size_reg_le (h : Fin 22 → ℕ) (ph : Fin 4 → ℕ) (pq : Fin 11 → ℕ) (gc : Fin 3 → ℕ) (tm : Fin 4 → ℕ) (M : ℕ)
    (h1 : ∀ j, Nat.size (h j) ≤ M) (h2 : ∀ j, Nat.size (ph j) ≤ M) (h3 : ∀ j, Nat.size (pq j) ≤ M)
    (h4 : ∀ j, Nat.size (gc j) ≤ M) (h5 : ∀ j, Nat.size (tm j) ≤ M) : ∀ j, Nat.size (reg h ph pq gc tm j) ≤ M := by
  unfold reg
  refine size_append_le _ _ M h1 (msz_le_of _ _ ?_)
  refine size_append_le _ _ M h2 (msz_le_of _ _ ?_)
  refine size_append_le _ _ M h3 (msz_le_of _ _ ?_)
  exact size_append_le _ _ M h4 (msz_le_of _ _ h5)

theorem size_hw_le (a0 a1 Cn Cd kn kd g i hB hG fl res tmp M : ℕ) (h0 : Nat.size a0 ≤ M) (h1 : Nat.size a1 ≤ M)
    (h2 : Nat.size Cn ≤ M) (h3 : Nat.size Cd ≤ M) (h4 : Nat.size kn ≤ M) (h5 : Nat.size kd ≤ M)
    (h6 : Nat.size g ≤ M) (h7 : Nat.size i ≤ M) (h8 : Nat.size hB ≤ M) (h9 : Nat.size hG ≤ M)
    (h10 : Nat.size fl ≤ M) (h11 : Nat.size res ≤ M) (h12 : Nat.size tmp ≤ M) :
    ∀ j, Nat.size (hw a0 a1 Cn Cd kn kd g i hB hG fl res tmp j) ≤ M := by
  intro j; fin_cases j <;> simp [hw] <;> assumption

theorem size_p4_le (a b c d M : ℕ) (h1 : Nat.size a ≤ M) (h2 : Nat.size b ≤ M) (h3 : Nat.size c ≤ M)
    (h4 : Nat.size d ≤ M) : ∀ j, Nat.size (p4 a b c d j) ≤ M := by
  intro j; fin_cases j <;> simp [p4] <;> assumption

theorem size_q11_le (N D r b M : ℕ) (h1 : Nat.size N ≤ M) (h2 : Nat.size D ≤ M) (h3 : Nat.size r ≤ M)
    (h4 : Nat.size b ≤ M) : ∀ j, Nat.size (q11 N D r b j) ≤ M := by
  intro j; fin_cases j <;> simp [q11] <;> assumption

theorem size_g3_le (x y M : ℕ) (h1 : Nat.size x ≤ M) (h2 : Nat.size y ≤ M) : ∀ j, Nat.size (g3 x y j) ≤ M := by
  intro j; fin_cases j <;> simp [g3] <;> assumption

end Sizes

/-! ### Bounds for the blocks -/

section Bounds
variable (k b₀ : ℕ)

theorem cost_detR_le (s : LS (22 + PR)) (hs : s.Straight) (r : Fin (22 + PR) → ℕ) (σ : Fin ab → ℕ)
    (M S B : ℕ) (hM : ∀ j, Nat.size (r j) ≤ M) (hS : s.steps r ≤ S) (hB : s.bm M ≤ B) :
    ((detR s).den k b₀ (Fin.append r σ)).cost 0 ≤
      ((S * opc k (max (max b₀ (msz σ)) (max (M + 1) B)) : ℕ) : ℝ≥0∞) := by
  rw [detR, RS.cost_det, LS.steps_rename (Fin.castAdd_injective _ _), append_comp_castAdd']
  have h1 := bitsS_rename (Fin.castAdd_injective (22 + PR) ab) b₀ s (Fin.append r σ)
  rw [append_comp_castAdd'] at h1
  have h2 := bitsS_le_of_straight (b₀ := max b₀ (mszOut (Fin.castAdd ab) (Fin.append r σ))) s hs r hM
  have h3 := mszOut_castAdd_le r σ
  have h4 : bitsS b₀ (s.rename (Fin.castAdd ab)) (Fin.append r σ) ≤ max (max b₀ (msz σ)) (max (M + 1) B) := by
    omega
  exact_mod_cast Nat.mul_le_mul hS (opc_mono' h4)

theorem cost_gcdR_le (h : Fin 22 → ℕ) (ph : Fin 4 → ℕ) (pq : Fin 11 → ℕ) (tm : Fin 4 → ℕ) (σ : Fin ab → ℕ)
    (x y M : ℕ) (hx : Nat.size x ≤ M) (hy : Nat.size y ≤ M)
    (hM : ∀ j, Nat.size (reg h ph pq (g3 x y) tm j) ≤ M) :
    ((gcdR ab).den k b₀ (Fin.append (reg h ph pq (g3 x y) tm) σ)).cost 0 ≤
      (((4 * M + 3) * (45 * opc k (max (max b₀ (msz σ)) (M + 1))) : ℕ) : ℝ≥0∞) := by
  refine ((RS.den_rename gMap_inj k 0 gcdRS b₀ _).2).trans ?_
  rw [zero_add, append_comp_gMap, ← gcdSt_eq]
  refine (gcdRS_cost k _ (x, y)).trans ?_
  have h1 : mszOut (gMap ab) (Fin.append (reg h ph pq (g3 x y) tm) σ) ≤ max M (msz σ) :=
    (mszOut_le_msz _).trans (msz_le_of _ _ (size_append_le _ _ _ (fun j => (hM j).trans (le_max_left _ _))
      (le_max_right _ _)))
  have h2 : Nat.size (max x y) ≤ M := by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have h3 : opc k (max (max b₀ (mszOut (gMap ab) (Fin.append (reg h ph pq (g3 x y) tm) σ)))
      (Nat.size (max (x, y).1 (x, y).2) + 1)) ≤ opc k (max (max b₀ (msz σ)) (M + 1)) :=
    opc_mono' (by simp only; omega)
  exact_mod_cast Nat.mul_le_mul (by simp only; omega) (Nat.mul_le_mul_left 45 h3)

theorem condC_var_le (v : Fin (22 + PR + ab)) (r : Fin (22 + PR) → ℕ) (σ : Fin ab → ℕ) (M : ℕ)
    (hM : ∀ j, Nat.size (r j) ≤ M) :
    condC k b₀ (.var v) (Fin.append r σ) + 2 * opc k (bitsE b₀ (.var v) (Fin.append r σ)) ≤
      5 * opc k (max (max b₀ (msz σ)) (M + 1)) := by
  have h : bitsE b₀ (.var v : LE (22 + PR + ab)) (Fin.append r σ) ≤ max (max b₀ (msz σ)) (M + 1) := by
    have := msz_le_of _ _ (size_append_le r σ (max M (msz σ)) (fun j => (hM j).trans (le_max_left _ _))
      (le_max_right _ _))
    simp only [bitsE, LE.mb]; omega
  unfold condC
  simp only [LE.steps]
  have := opc_mono' (k := k) h
  omega

end Bounds




theorem phProgs_straight : phNone.Straight ∧ phRej.Straight ∧ phSetPow.Straight ∧ phAcc1.Straight ∧
    phAcc2.Straight ∧ phAcc3.Straight ∧ phAcc4.Straight := by
  simp [phNone, phRej, phSetPow, phAcc1, phAcc2, phAcc3, phAcc4, lseq, setC, LS.Straight]

theorem phProgs_steps (r : Fin (22 + PR) → ℕ) : phNone.steps r ≤ 100 ∧ phRej.steps r ≤ 100 ∧
    phSetPow.steps r ≤ 100 ∧ phAcc1.steps r ≤ 100 ∧ phAcc2.steps r ≤ 100 ∧ phAcc3.steps r ≤ 100 ∧
    phAcc4.steps r ≤ 100 := by
  simp [phNone, phRej, phSetPow, phAcc1, phAcc2, phAcc3, phAcc4, lseq, setC, eTwoD, eTwoDN, LS.steps, LE.steps]

theorem size_two : Nat.size 2 = 2 := by
  have := Nat.size_pow (n := 1); simpa using this

theorem phAcc1_bm (M : ℕ) : phAcc1.bm M ≤ 16 * M + 32 := by
  simp only [phAcc1, lseq, setC, eTwoD, eTwoDN, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, Nat.size_zero, Nat.size_one,
    size_two]
  have e1 : max (2 + M) M = 2 + M := max_eq_left (by omega)
  have e2 : max M (M + (2 + M + 1)) = M + (2 + M + 1) := max_eq_right (by omega)
  simp only [e1, e2, max_le_iff]
  omega
theorem phAcc2_bm (M : ℕ) : phAcc2.bm M ≤ 16 * M + 32 := by
  simp only [phAcc2, lseq, setC, eTwoD, eTwoDN, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, Nat.size_zero, Nat.size_one,
    size_two]
  omega
theorem phAcc3_bm (M : ℕ) : phAcc3.bm M ≤ 16 * M + 32 := by
  simp only [phAcc3, lseq, setC, eTwoD, eTwoDN, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, Nat.size_zero, Nat.size_one,
    size_two]
  omega
theorem phAcc4_bm (M : ℕ) : phAcc4.bm M ≤ 16 * M + 32 := by
  simp only [phAcc4, lseq, setC, eTwoD, eTwoDN, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, Nat.size_zero, Nat.size_one,
    size_two]
  omega
theorem phSetPow_bm (M : ℕ) : phSetPow.bm M ≤ 16 * M + 32 := by
  simp only [phSetPow, lseq, setC, eTwoD, eTwoDN, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, Nat.size_zero, Nat.size_one,
    size_two]
  omega
theorem phNone_bm (M : ℕ) : phNone.bm M ≤ 16 * M + 32 := by
  simp only [phNone, lseq, setC, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, Nat.size_zero, Nat.size_one]
  omega
theorem phRej_bm (M : ℕ) : phRej.bm M ≤ 16 * M + 32 := by
  simp only [phRej, lseq, setC, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, Nat.size_zero, Nat.size_one]
  omega



theorem size_le_log2_succ (n : ℕ) : Nat.size n ≤ Nat.log2 n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Nat.size_le.2 Nat.lt_log2_self

theorem size_num_le (q : ℚ) : Nat.size q.num.toNat ≤ bitSize q := by
  have h1 := size_le_log2_succ q.num.toNat
  have h2 : Nat.log2 q.num.toNat ≤ Nat.log2 q.num.natAbs := log2_mono (by omega)
  unfold bitSize; omega

theorem size_den_le (q : ℚ) : Nat.size q.den ≤ bitSize q := by
  have h1 := size_le_log2_succ q.den
  unfold bitSize; omega

/-- The geometric draw's parameter `(C − 1)/C = (Cₙ − C_d)/Cₙ` is reduced, so its size pays for `Cₙ`. -/
theorem size_Cn_le_bitSize (Cn Cd : ℕ) (hCd : 0 < Cd) (hCC : Cd ≤ Cn) (hcop : Nat.Coprime Cn Cd) (C : ℚ)
    (hC : (Cn : ℚ) / Cd = C) : Nat.size Cn + 1 ≤ 1 * (bitSize ((C - 1) / C) + 1) := by
  have hCn : 0 < Cn := lt_of_lt_of_le hCd hCC
  have hq : (C - 1) / C = ((Cn - Cd : ℕ) : ℚ) / Cn := by
    rw [← hC, Nat.cast_sub hCC]
    have : (Cd : ℚ) ≠ 0 := by exact_mod_cast hCd.ne'
    have : (Cn : ℚ) ≠ 0 := by exact_mod_cast hCn.ne'
    field_simp
  have hg : Nat.gcd (Cn - Cd) Cn = 1 := by
    have hd1 : Nat.gcd (Cn - Cd) Cn ∣ Cn := Nat.gcd_dvd_right _ _
    have hd2 : Nat.gcd (Cn - Cd) Cn ∣ Cn - Cd := Nat.gcd_dvd_left _ _
    have hd3 : Nat.gcd (Cn - Cd) Cn ∣ Cd := by
      have := Nat.dvd_sub hd1 hd2; rwa [Nat.sub_sub_self hCC] at this
    have := Nat.dvd_gcd hd1 hd3
    rw [Nat.Coprime.gcd_eq_one hcop] at this
    exact Nat.dvd_one.1 this
  have hden : ((C - 1) / C).den = Cn := by
    rw [hq, (rat_div_num_den _ _ hCn).2, hg, Nat.div_one]
  have h1 := size_den_le ((C - 1) / C)
  rw [hden] at h1
  have h2 := size_le_log2_succ Cn
  unfold bitSize at h1 ⊢
  rw [hden] at *
  omega

/-- The coin's parameter `q = 2ε_d/(2ε_d + εₙ)` has a reduced denominator at least half of `2ε_d + εₙ`. -/
theorem size_powD_le (en ed : ℕ) (hed : 0 < ed) (hcop : Nat.Coprime en ed) (q : ℚ)
    (hq : ((2 * ed : ℕ) : ℚ) / ((2 * ed + en : ℕ) : ℚ) = q) :
    Nat.size (2 * ed + en) + 1 ≤ 1 * (bitSize q + 1) := by
  have hD : 0 < 2 * ed + en := by omega
  have hden : q.den = (2 * ed + en) / Nat.gcd (2 * ed) (2 * ed + en) := by
    rw [← hq]; exact (rat_div_num_den _ _ hD).2
  have hg : Nat.gcd (2 * ed) (2 * ed + en) ≤ 2 := by
    have hd1 : Nat.gcd (2 * ed) (2 * ed + en) ∣ 2 * ed := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (2 * ed) (2 * ed + en) ∣ 2 * ed + en := Nat.gcd_dvd_right _ _
    have hd3 : Nat.gcd (2 * ed) (2 * ed + en) ∣ en := by
      have := Nat.dvd_sub hd2 hd1; rwa [Nat.add_sub_cancel_left] at this
    have hd4 : Nat.gcd (2 * ed) (2 * ed + en) ∣ Nat.gcd (2 * en) (2 * ed) :=
      Nat.dvd_gcd (Dvd.dvd.mul_left hd3 2) hd1
    rw [Nat.gcd_mul_left, Nat.Coprime.gcd_eq_one hcop, mul_one] at hd4
    exact Nat.le_of_dvd (by norm_num) hd4
  have hgpos : 0 < Nat.gcd (2 * ed) (2 * ed + en) := Nat.gcd_pos_of_pos_right _ hD
  -- `D ≤ 2 q.den + 1`
  have hDq : 2 * ed + en < 2 * (q.den + 1) := by
    rw [hden]
    have := Nat.div_add_mod (2 * ed + en) (Nat.gcd (2 * ed) (2 * ed + en))
    have := Nat.mod_lt (2 * ed + en) hgpos
    interval_cases h : Nat.gcd (2 * ed) (2 * ed + en) <;> omega
  have h1 : Nat.size (2 * ed + en) ≤ Nat.size q.den + 1 := by
    rw [Nat.size_le]
    have := Nat.lt_size_self q.den
    rw [pow_succ]; omega
  have h2 := size_den_le q
  have h3 := size_le_log2_succ q.den
  unfold bitSize at h2 ⊢
  omega



/-! ### The accept chain -/

/-- Closing size goals for records. -/
macro "szb" : tactic => `(tactic| first | (rw [Nat.size_zero]; exact Nat.zero_le _) | assumption)

theorem phAccept_cost (k b₀ : ℕ) (σin : Fin ab → ℕ) (Cn Cd kn kd en ed j X : ℕ)
    (hCn0 : 0 < Cn) (hen0 : 0 < en) (hed0 : 0 < ed) (hkn0 : 0 < kn) (hX1 : 1 ≤ X)
    (hCn : Nat.size Cn ≤ X) (hCd : Nat.size Cd ≤ X) (hkn : Nat.size kn ≤ X) (hkd : Nat.size kd ≤ X)
    (hen : Nat.size en ≤ X) (hed : Nat.size ed ≤ X) (hj : Nat.size j ≤ X) (h2ed : Nat.size (2 * ed) ≤ X)
    (hD : Nat.size (2 * ed + en) ≤ X) (hx1 : Nat.size (Cn * (2 * ed + en)) ≤ X) (hy1 : Nat.size (2 * Cd * ed) ≤ X)
    (h2kn : Nat.size (2 * kn) ≤ X) :
    (withTest k b₀ (.var (Fin.castAdd ab (vP 2))) (phAccept ab) (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) 0 1) (g3 0 0) (p4 0 0 0 0)) σin)).cost 0 ≤
      ((1000 * (X + 1) * opc k (max (max b₀ (msz σin)) (16 * X + 40)) : ℕ) : ℝ≥0∞) := by
  rw [phAccept, withTest_seq, law_detR, exec_phAcc1, withTest_seq, law_gcdR, withTest_seq, law_detR, exec_phAcc2,
    withTest_seq, law_gcdR, withTest_seq, law_detR, exec_phAcc3, withTest_seq, law_gcdR, withTest_detR, exec_phAcc4]
  set x1 := Cn * (2 * ed + en) with hx1_def
  set y1 := 2 * Cd * ed with hy1_def
  set g1 := Nat.gcd x1 y1 with hg1_def
  set g2 := Nat.gcd en (2 * ed) with hg2_def
  set g3' := Nat.gcd (2 * kn) kd with hg3_def
  have hx1p : 0 < x1 := Nat.mul_pos hCn0 (by omega)
  have hg1 : Nat.size g1 ≤ X := (Nat.size_le_size (Nat.gcd_le_left _ hx1p)).trans hx1
  have hg2 : Nat.size g2 ≤ X := (Nat.size_le_size (Nat.gcd_le_left _ hen0)).trans hen
  have hg3 : Nat.size g3' ≤ X := (Nat.size_le_size (Nat.gcd_le_left _ (by omega))).trans h2kn
  have hc1 : Nat.size (x1 / g1) ≤ X := (Nat.size_le_size (Nat.div_le_self _ _)).trans hx1
  have hc2 : Nat.size (y1 / g1) ≤ X := (Nat.size_le_size (Nat.div_le_self _ _)).trans hy1
  have hc3 : Nat.size (en / g2) ≤ X := (Nat.size_le_size (Nat.div_le_self _ _)).trans hen
  have hc4 : Nat.size (2 * ed / g2) ≤ X := (Nat.size_le_size (Nat.div_le_self _ _)).trans h2ed
  have hc5 : Nat.size (2 * kn / g3') ≤ X := (Nat.size_le_size (Nat.div_le_self _ _)).trans h2kn
  have hc6 : Nat.size (kd / g3') ≤ X := (Nat.size_le_size (Nat.div_le_self _ _)).trans hkd
  have hc7 : Nat.size (x1 / g1 - y1 / g1) ≤ X := (Nat.size_le_size (Nat.sub_le _ _)).trans hc1
  have hsub : Nat.size (Cn - Cd) ≤ X := (Nat.size_le_size (Nat.sub_le _ _)).trans hCn
  have h1 : Nat.size 1 ≤ X := by simpa using hX1
  clear_value x1 y1 g1 g2 g3'
  set m := msz σin
  set Op := opc k (max (max b₀ m) (16 * X + 40))
  have hdet : ∀ (P : LS (22 + PR)), P.Straight → (∀ r, P.steps r ≤ 100) → P.bm X ≤ 16 * X + 32 →
      ∀ r : Fin (22 + PR) → ℕ, (∀ i, Nat.size (r i) ≤ X) →
      ((detR P).den k b₀ (Fin.append r σin)).cost 0 ≤ ((100 * Op : ℕ) : ℝ≥0∞) := by
    intro P hP hS hB r hr
    refine (cost_detR_le k b₀ P hP r σin X 100 (16 * X + 32) hr (hS r) hB).trans ?_
    exact_mod_cast Nat.mul_le_mul_left 100 (opc_mono' (by omega))
  have hgcd : ∀ (h : Fin 22 → ℕ) (ph : Fin 4 → ℕ) (pq : Fin 11 → ℕ) (tm : Fin 4 → ℕ) (x y : ℕ),
      Nat.size x ≤ X → Nat.size y ≤ X → (∀ i, Nat.size (reg h ph pq (g3 x y) tm i) ≤ X) →
      ((gcdR ab).den k b₀ (Fin.append (reg h ph pq (g3 x y) tm) σin)).cost 0 ≤
        (((4 * X + 3) * (45 * Op) : ℕ) : ℝ≥0∞) := by
    intro h ph pq tm x y hx hy hr
    refine (cost_gcdR_le k b₀ h ph pq tm σin x y X hx hy hr).trans ?_
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 45 (opc_mono' (by omega)))
  have hc8 : ∀ r : Fin (22 + PR) → ℕ, (∀ i, Nat.size (r i) ≤ X) →
      (condC k b₀ (.var (Fin.castAdd ab (vP 2))) (Fin.append r σin) : ℝ≥0∞) ≤ ((5 * Op : ℕ) : ℝ≥0∞) := by
    intro r hr
    have := condC_var_le k b₀ (Fin.castAdd ab (vP 2)) r σin X hr
    have h' : opc k (max (max b₀ m) (X + 1)) ≤ Op := opc_mono' (by omega)
    exact_mod_cast (le_trans (Nat.le_add_right _ _) this).trans (Nat.mul_le_mul_left 5 h')
  obtain ⟨-, -, -, s1, s2, s3, s4⟩ := phProgs_straight
  have st := phProgs_steps
  have b1 : ((detR phAcc1).den k b₀ (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) 0 1) (g3 0 0) (p4 0 0 0 0)) σin)).cost 0 ≤ ((100 * Op : ℕ) : ℝ≥0∞) := by
    refine hdet phAcc1 s1 (fun r => (st r).2.2.2.1) (phAcc1_bm X) _ ?_
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals szb
  have b2 : ((gcdR ab).den k b₀ (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 x1 y1) (p4 0 0 0 0)) σin)).cost 0 ≤ (((4 * X + 3) * (45 * Op) : ℕ) : ℝ≥0∞) := by
    refine hgcd _ _ _ _ _ _ hx1 hy1 ?_
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals szb
  have b3 : ((detR phAcc2).den k b₀ (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 g1 0) (p4 0 0 0 0)) σin)).cost 0 ≤ ((100 * Op : ℕ) : ℝ≥0∞) := by
    refine hdet phAcc2 s2 (fun r => (st r).2.2.2.2.1) (phAcc2_bm X) _ ?_
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals szb
  have b4 : ((gcdR ab).den k b₀ (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 en (2 * ed)) (p4 (x1 / g1) (y1 / g1) 0 0)) σin)).cost 0 ≤ (((4 * X + 3) * (45 * Op) : ℕ) : ℝ≥0∞) := by
    refine hgcd _ _ _ _ _ _ hen h2ed ?_
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals szb
  have b5 : ((detR phAcc3).den k b₀ (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 g2 0) (p4 (x1 / g1) (y1 / g1) 0 0)) σin)).cost 0 ≤ ((100 * Op : ℕ) : ℝ≥0∞) := by
    refine hdet phAcc3 s3 (fun r => (st r).2.2.2.2.2.1) (phAcc3_bm X) _ ?_
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals szb
  have b6 : ((gcdR ab).den k b₀ (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 (2 * kn) kd) (p4 (x1 / g1) (y1 / g1) (en / g2) (2 * ed / g2))) σin)).cost 0 ≤ (((4 * X + 3) * (45 * Op) : ℕ) : ℝ≥0∞) := by
    refine hgcd _ _ _ _ _ _ h2kn hkd ?_
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals szb
  have b7 : ((detR phAcc4).den k b₀ (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 g3' 0) (p4 (x1 / g1) (y1 / g1) (en / g2) (2 * ed / g2))) σin)).cost 0 ≤ ((100 * Op : ℕ) : ℝ≥0∞) := by
    refine hdet phAcc4 s4 (fun r => (st r).2.2.2.2.2.2) (phAcc4_bm X) _ ?_
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals szb
  have b8 : (condC k b₀ (.var (Fin.castAdd ab (vP 2))) (Fin.append (reg (hw (x1 / g1 - y1 / g1) (x1 / g1) (x1 / g1) (y1 / g1) (2 * kn / g3') (kd / g3') 0 j 0 0 1 0 0) (p4 (en / g2) (2 * ed / g2) 1 0) (q11 0 0 0 0) (g3 0 0) (p4 0 0 0 0)) σin) : ℝ≥0∞) ≤ ((5 * Op : ℕ) : ℝ≥0∞) := by
    refine hc8 _ ?_
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals szb
  have hsum : 100 * Op + ((4 * X + 3) * (45 * Op) + (100 * Op + ((4 * X + 3) * (45 * Op) + (100 * Op +
      ((4 * X + 3) * (45 * Op) + (100 * Op + 5 * Op)))))) ≤ 1000 * (X + 1) * Op := by
    have e : 100 * Op + ((4 * X + 3) * (45 * Op) + (100 * Op + ((4 * X + 3) * (45 * Op) + (100 * Op +
        ((4 * X + 3) * (45 * Op) + (100 * Op + 5 * Op)))))) = (810 + 540 * X) * Op := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ (by omega)
  calc _ ≤ ((100 * Op : ℕ) : ℝ≥0∞) + ((((4 * X + 3) * (45 * Op) : ℕ) : ℝ≥0∞) + (((100 * Op : ℕ) : ℝ≥0∞) +
        ((((4 * X + 3) * (45 * Op) : ℕ) : ℝ≥0∞) + (((100 * Op : ℕ) : ℝ≥0∞) + ((((4 * X + 3) * (45 * Op) : ℕ) : ℝ≥0∞) +
        (((100 * Op : ℕ) : ℝ≥0∞) + ((5 * Op : ℕ) : ℝ≥0∞))))))) :=
        add_le_add b1 (add_le_add b2 (add_le_add b3 (add_le_add b4 (add_le_add b5 (add_le_add b6
          (add_le_add b7 b8))))))
    _ ≤ _ := by exact_mod_cast hsum


/-- **The phase after the walk returned `none`**: exit with `true`. -/
theorem phaseNone_cost (k b₀ : ℕ) (baseRS : RS ab) (o : Fin ab) (σin : Fin ab → ℕ) (Cn Cd kn kd en ed X : ℕ)
    (hX1 : 1 ≤ X) (hCn : Nat.size Cn ≤ X) (hCd : Nat.size Cd ≤ X) (hkn : Nat.size kn ≤ X)
    (hkd : Nat.size kd ≤ X) (hen : Nat.size en ≤ X) (hed : Nat.size ed ≤ X) :
    (withTest k b₀ (.var (Fin.castAdd ab (vP 2)))
      (.ite (tW ab 19) (.seq (detR phSetPow) (.seq (powR ab) (.ite (tQ ab 10) (phAccept ab) (detR phRej))))
        (detR phNone))
      (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 0 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0)
        (p4 0 0 0 0)) σin)).cost 0 ≤
      ((110 * opc k (max (max b₀ (msz σin)) (16 * X + 40)) : ℕ) : ℝ≥0∞) := by
  have hsub : Nat.size (Cn - Cd) ≤ X := (Nat.size_le_size (Nat.sub_le _ _)).trans hCn
  have h1 : Nat.size 1 ≤ X := by simpa using hX1
  rw [withTest_ite, if_neg (by simp [tW, LE.eval]), withTest_detR, exec_phNone]
  have r0 : ∀ i, Nat.size (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 0 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0)
      (p4 0 0 0 0) i) ≤ X := by
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals szb
  have r1 : ∀ i, Nat.size (reg (hw 0 0 0 0 0 0 0 0 0 0 0 0 0) (p4 0 0 0 1) (q11 0 0 0 0) (g3 0 0)
      (p4 0 0 0 0) i) ≤ X := by
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals szb
  set m := msz σin
  set Op := opc k (max (max b₀ m) (16 * X + 40))
  have b0 := (condC_var_le k b₀ (Fin.castAdd ab (vW 19)) _ σin X r0).trans
    (Nat.mul_le_mul_left 5 (opc_mono' (k := k) (show max (max b₀ m) (X + 1) ≤ max (max b₀ m) (16 * X + 40) by omega)))
  have b1 := (cost_detR_le k b₀ phNone phProgs_straight.1 _ σin X 100 (16 * X + 32) r0 ((phProgs_steps _).1)
    (phNone_bm X)).trans (show _ ≤ ((100 * Op : ℕ) : ℝ≥0∞) by
      exact_mod_cast Nat.mul_le_mul_left 100 (opc_mono' (by omega)))
  have b2 := (le_trans (Nat.le_add_right _ _) (condC_var_le k b₀ (Fin.castAdd ab (vP 2)) _ σin X r1)).trans
    (Nat.mul_le_mul_left 5 (opc_mono' (k := k) (show max (max b₀ m) (X + 1) ≤ max (max b₀ m) (16 * X + 40) by omega)))
  calc _ ≤ ((5 * Op : ℕ) : ℝ≥0∞) + (((100 * Op : ℕ) : ℝ≥0∞) + ((5 * Op : ℕ) : ℝ≥0∞)) := by
        gcongr
        all_goals first | exact_mod_cast b0 | exact_mod_cast b2
    _ = ((110 * Op : ℕ) : ℝ≥0∞) := by push_cast; ring


/-- **The phase after the walk exited at `j`**, given the coin `R`'s implementation. -/
theorem phaseSome_cost (k b₀ : ℕ) (σin : Fin ab → ℕ) (Cn Cd kn kd en ed j X : ℕ)
    (hCn0 : 0 < Cn) (hen0 : 0 < en) (hed0 : 0 < ed) (hkn0 : 0 < kn) (hX1 : 1 ≤ X)
    (hCn : Nat.size Cn ≤ X) (hCd : Nat.size Cd ≤ X) (hkn : Nat.size kn ≤ X) (hkd : Nat.size kd ≤ X)
    (hen : Nat.size en ≤ X) (hed : Nat.size ed ≤ X) (hj : Nat.size j ≤ X) (h2ed : Nat.size (2 * ed) ≤ X)
    (hD : Nat.size (2 * ed + en) ≤ X) (hx1 : Nat.size (Cn * (2 * ed + en)) ≤ X) (hy1 : Nat.size (2 * Cd * ed) ≤ X)
    (h2kn : Nat.size (2 * kn) ≤ X) (R : Rand Bool) (Kp : ℝ≥0∞) {e : ℕ}
    (hpow : Impl ((powR ab).den k b₀ (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) j 0)
      (g3 0 0) (p4 0 0 0 0)) σin)) R (fun B => Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0)
        (q11 (2 * ed) (2 * ed + en) 0 B.toNat) (g3 0 0) (p4 0 0 0 0)) σin) Kp e) :
    (withTest k b₀ (.var (Fin.castAdd ab (vP 2)))
      (.ite (tW ab 19) (.seq (detR phSetPow) (.seq (powR ab) (.ite (tQ ab 10) (phAccept ab) (detR phRej))))
        (detR phNone))
      (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 1 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0) (p4 0 0 0 0)) σin)).cost 0 ≤
      ((1110 * (X + 1) * opc k (max (max b₀ (msz σin)) (16 * X + 40)) : ℕ) : ℝ≥0∞) + Kp * (R.cost e + 1) := by
  have hsub : Nat.size (Cn - Cd) ≤ X := (Nat.size_le_size (Nat.sub_le _ _)).trans hCn
  have h1 : Nat.size 1 ≤ X := by simpa using hX1
  rw [withTest_ite, if_pos (by simp [tW, LE.eval]), withTest_seq, law_detR, exec_phSetPow, withTest_seq, hpow.1]
  beta_reduce
  have r0 : ∀ i, Nat.size (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 1 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0) (p4 0 0 0 0) i) ≤ X := by
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals szb
  have r1 : ∀ i, Nat.size (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0) (p4 0 0 0 0) i) ≤ X := by
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals szb
  have r2 : ∀ B : Bool, ∀ i, Nat.size (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) 0 B.toNat)
      (g3 0 0) (p4 0 0 0 0) i) ≤ X := by
    intro B
    have hb : Nat.size B.toNat ≤ X := by cases B <;> simp <;> omega
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals szb
  have r3 : ∀ i, Nat.size (reg (hw 0 0 0 0 0 0 0 0 0 0 0 0 0) (p4 0 0 0 0) (q11 0 0 0 0) (g3 0 0)
      (p4 0 0 0 0) i) ≤ X := by
    refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
      (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
    all_goals szb
  set m := msz σin
  set Op := opc k (max (max b₀ m) (16 * X + 40))
  have hop : opc k (max (max b₀ m) (X + 1)) ≤ Op := opc_mono' (by omega)
  have hop' : opc k (max (max b₀ m) (max (X + 1) (16 * X + 32))) ≤ Op := opc_mono' (by omega)
  have b0 := (condC_var_le k b₀ (Fin.castAdd ab (vW 19)) _ σin X r0).trans (Nat.mul_le_mul_left 5 hop)
  have b1 := (cost_detR_le k b₀ phSetPow phProgs_straight.2.2.1 _ σin X 100 (16 * X + 32) r0
    ((phProgs_steps _).2.2.1) (phSetPow_bm X)).trans (show _ ≤ ((100 * Op : ℕ) : ℝ≥0∞) by
      exact_mod_cast Nat.mul_le_mul_left 100 hop')
  -- after the coin
  have b2 : ∀ B : Bool, (withTest k b₀ (.var (Fin.castAdd ab (vP 2))) (.ite (tQ ab 10) (phAccept ab) (detR phRej))
      (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) 0 B.toNat) (g3 0 0) (p4 0 0 0 0))
        σin)).cost 0 ≤ ((1005 * (X + 1) * Op : ℕ) : ℝ≥0∞) := by
    intro B
    rw [withTest_ite]
    have c0 := (condC_var_le k b₀ (Fin.castAdd ab (vQ 10)) _ σin X (r2 B)).trans (Nat.mul_le_mul_left 5 hop)
    cases B
    · rw [if_neg (by simp [tQ, LE.eval]), Bool.toNat_false, withTest_detR, exec_phRej]
      have c1 := (cost_detR_le k b₀ phRej phProgs_straight.2.1 _ σin X 100 (16 * X + 32) (r2 false)
        ((phProgs_steps _).2.1) (phRej_bm X)).trans (show _ ≤ ((100 * Op : ℕ) : ℝ≥0∞) by
          exact_mod_cast Nat.mul_le_mul_left 100 hop')
      have c2 := (le_trans (Nat.le_add_right _ _) (condC_var_le k b₀ (Fin.castAdd ab (vP 2)) _ σin X r3)).trans
        (Nat.mul_le_mul_left 5 hop)
      calc _ ≤ ((5 * Op : ℕ) : ℝ≥0∞) + (((100 * Op : ℕ) : ℝ≥0∞) + ((5 * Op : ℕ) : ℝ≥0∞)) := by
            gcongr
            all_goals first | exact_mod_cast c0 | exact_mod_cast c1 | exact_mod_cast c2
        _ ≤ _ := by
            rw [← Nat.cast_add, ← Nat.cast_add]
            exact_mod_cast (show 5 * Op + (100 * Op + 5 * Op) ≤ 1005 * (X + 1) * Op by nlinarith)
    · rw [if_pos (by simp [tQ, LE.eval]), Bool.toNat_true]
      have c1 := phAccept_cost k b₀ σin Cn Cd kn kd en ed j X hCn0 hen0 hed0 hkn0 hX1 hCn hCd hkn hkd hen hed hj
        h2ed hD hx1 hy1 h2kn
      calc _ ≤ ((5 * Op : ℕ) : ℝ≥0∞) + ((1000 * (X + 1) * Op : ℕ) : ℝ≥0∞) := by
            gcongr
            exact_mod_cast c0
        _ ≤ _ := by
            rw [← Nat.cast_add]
            exact_mod_cast (show 5 * Op + 1000 * (X + 1) * Op ≤ 1005 * (X + 1) * Op by nlinarith)
  have b3 : ∑' B, R.dist B * (withTest k b₀ (.var (Fin.castAdd ab (vP 2))) (.ite (tQ ab 10) (phAccept ab) (detR phRej))
      (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) 0 B.toNat) (g3 0 0) (p4 0 0 0 0))
        σin)).cost 0 ≤ ((1005 * (X + 1) * Op : ℕ) : ℝ≥0∞) := tsum_le_of_supp' R _ _ fun B _ => b2 B
  calc _ ≤ ((5 * Op : ℕ) : ℝ≥0∞) + (((100 * Op : ℕ) : ℝ≥0∞) + (Kp * (R.cost e + 1) +
        ((1005 * (X + 1) * Op : ℕ) : ℝ≥0∞))) :=
        add_le_add (by exact_mod_cast b0) (add_le_add b1 (add_le_add hpow.2 (le_of_eq_of_le rfl b3)))
    _ ≤ _ := by
        have : 5 * Op + (100 * Op + 1005 * (X + 1) * Op) ≤ 1110 * (X + 1) * Op := by nlinarith
        calc ((5 * Op : ℕ) : ℝ≥0∞) + (((100 * Op : ℕ) : ℝ≥0∞) + (Kp * (R.cost e + 1) +
              ((1005 * (X + 1) * Op : ℕ) : ℝ≥0∞)))
            = (((5 * Op + (100 * Op + 1005 * (X + 1) * Op)) : ℕ) : ℝ≥0∞) + Kp * (R.cost e + 1) := by
              push_cast; ring
          _ ≤ _ := by gcongr


/-! ### Helpers -/

theorem size_two_mul_le (x : ℕ) : Nat.size (2 * x) ≤ Nat.size x + 1 := by
  rw [Nat.size_le]; have := Nat.lt_size_self x; rw [pow_succ]; omega

theorem size_mul_le' (x y : ℕ) : Nat.size (x * y) ≤ Nat.size x + Nat.size y := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)

theorem size_add_le' (x y : ℕ) : Nat.size (x + y) ≤ max (Nat.size x) (Nat.size y) + 1 := by
  rw [Nat.size_le]
  have h1 := Nat.lt_size_self x
  have h2 := Nat.lt_size_self y
  have h3 : 2 ^ Nat.size x ≤ 2 ^ max (Nat.size x) (Nat.size y) := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have h4 : 2 ^ Nat.size y ≤ 2 ^ max (Nat.size x) (Nat.size y) := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  rw [pow_succ]; omega

theorem mszOut_wMap_le (h : Fin 22 → ℕ) (ph : Fin 4 → ℕ) (pq : Fin 11 → ℕ) (gc : Fin 3 → ℕ) (tm : Fin 4 → ℕ)
    (σ : Fin ab → ℕ) : mszOut (wMap ab) (Fin.append (reg h ph pq gc tm) σ) ≤
      msz (Fin.append ph (Fin.append pq (Fin.append gc tm))) := by
  unfold mszOut
  refine Finset.sup_le fun j _ => ?_
  split_ifs with hj
  · exact Nat.zero_le _
  · revert hj
    refine Fin.addCases (fun i => ?_) (fun i hi => absurd ⟨Fin.natAdd 22 i, by simp [wMap]⟩ hi) j
    intro hi
    revert hi
    refine Fin.addCases (fun a ha => absurd ⟨Fin.castAdd ab a, by simp [wMap, vW]⟩ ha) (fun a _ => ?_) i
    simp only [Fin.append_left, reg, Fin.append_right]
    exact size_le_msz _ a

theorem one_le_bernoulliPow_cost (q : ℚ) (j : ℕ) (hj : 1 ≤ j) (e : ℕ) : 1 ≤ (bernoulliPow q j).cost e := by
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
  refine le_trans ?_ (cost_iter_ge e (r + 1) (powBody q))
  simp only [powBody, Nat.add_one_ne_zero, ↓reduceIte]
  rw [Rand.cost_bind_work]
  have : 1 ≤ 1 * (Nat.log2 (r + 1) + 1) ^ e := by rw [one_mul]; exact Nat.one_le_pow _ _ (by omega)
  exact le_trans (by exact_mod_cast this) le_self_add

/-! ### Constants -/

/-- The coin `R`'s constant (before its inflation). -/
def KP0 (k b m : ℕ) : ℕ := 10 * 143 * 2 ^ 107 * 4 ^ 107 * 5 ^ 53 * KR k (max b m)
/-- The deterministic part of a phase that exits at `j`. -/
def KPS (k b m : ℕ) : ℕ := 1110 * 11 * 201 ^ 53 * KR k (max b m)
/-- The deterministic part of a phase that returns `true`. -/
def KPN (k b m : ℕ) : ℕ := 110 * 57 ^ 53 * KR k (max b m)
/-- **A phase's constant.** -/
def KPhase (Kb : ℝ≥0∞) (cb k b m : ℕ) : ℝ≥0∞ := KWalk Kb cb k b m + KPN k b m + KPS k b m + 2 * KP0 k b m


/-- **One phase, implemented**: the phase step with the loop's test implements `phaseBody` at a phase start. -/
theorem phaseStep_impl (k b₀ : ℕ) (baseRS : RS ab) (o : Fin ab) (σin : Fin ab → ℕ) (ho : σin o = 0)
    (base : Rand Bool) (hmass : base.mass = 1) (Kb : ℝ≥0∞) (cb e₁ : ℕ)
    (hbase : ∀ b, Impl (baseRS.den k b σin) base (fun B => Function.update σin o B.toNat)
      (Kb * (((b + 1) ^ cb : ℕ) : ℝ≥0∞)) e₁)
    (hb1 : 1 ≤ base.cost e₁)
    (s : HuberState) (hsC : 2 ≤ s.C) (hsε : 0 < s.ε) (hsk : 0 < s.k) {e : ℕ} (he : cb + e₁ ≤ e) (he' : 160 ≤ e) :
    Impl (withTest k b₀ (.var (Fin.castAdd ab (vP 2))) (phaseStep baseRS o) (phEnc σin s)) (phaseBody base s)
      (Sum.elim (phEnc σin) (phOut σin)) (KPhase Kb cb k b₀ (msz σin)) e := by
  classical
  refine ⟨fun G => ?_, ?_⟩
  · rw [withTest, tsum_bind]
    simp_rw [tsum_work, tsum_rpure]
    exact phaseStep_law k b₀ baseRS o σin ho base (fun b H => (hbase b).1 H) s hsC hsε hsk G
  -- the fields
  obtain ⟨hC, hcopC, hCn0⟩ := rat_pos_num_den (show (0 : ℚ) < s.C by linarith)
  obtain ⟨hε, hcopε, hen0⟩ := rat_pos_num_den hsε
  obtain ⟨hk, -, hkn0⟩ := rat_pos_num_den hsk
  have hCd0 : 0 < s.C.den := s.C.den_pos
  have hed0 : 0 < s.ε.den := s.ε.den_pos
  have hkd0 : 0 < s.k.den := s.k.den_pos
  have hsz : Nat.size s.C.num.toNat ≤ s.size ∧ Nat.size s.C.den ≤ s.size ∧ Nat.size s.ε.num.toNat ≤ s.size ∧
      Nat.size s.ε.den ≤ s.size ∧ Nat.size s.k.num.toNat ≤ s.size ∧ Nat.size s.k.den ≤ s.size := by
    have := size_num_le s.C; have := size_den_le s.C; have := size_num_le s.ε; have := size_den_le s.ε
    have := size_num_le s.k; have := size_den_le s.k
    unfold HuberState.size; omega
  obtain ⟨sC1, sC2, sε1, sε2, sk1, sk2⟩ := hsz
  set Cn := s.C.num.toNat with hCn_def
  set Cd := s.C.den with hCd_def
  set en := s.ε.num.toNat with hen_def
  set ed := s.ε.den with hed_def
  set kn := s.k.num.toNat with hkn_def
  set kd := s.k.den with hkd_def
  set L := s.size with hL
  set m := msz σin with hm
  have hCC : Cd ≤ Cn := by
    have : (1 : ℚ) ≤ (Cn : ℚ) / Cd := by rw [hC]; linarith
    rw [le_div_iff₀ (by exact_mod_cast hCd0), one_mul] at this
    exact_mod_cast this
  have hC2 : 2 * Cd ≤ Cn := by
    have : (2 : ℚ) ≤ (Cn : ℚ) / Cd := by rw [hC]; exact hsC
    rw [le_div_iff₀ (by exact_mod_cast hCd0)] at this
    exact_mod_cast this
  have hc1 := size_Cn_le_bitSize Cn Cd hCd0 hCC hcopC s.C hC
  -- the phase's cost, from the walk and the coins
  rw [phaseBody_cost]
  set W := (huberWalk base s.C s.k s.size s.i).cost e with hW
  have hw0 : hw (Cn - Cd) Cn Cn Cd kn kd 0 s.i 0 0 1 0 0 = walkH Cn Cd kn kd s.i 1 0 := rfl
  rw [phEnc, phSt, hw0, phaseStep, withTest_seq]
  -- the walk
  have hmo : mszOut (wMap ab) (Fin.append (reg (walkH Cn Cd kn kd s.i 1 0) (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0)
      (p4 0 0 0 0)) σin) ≤ L + 1 := by
    refine (mszOut_wMap_le _ _ _ _ _ σin).trans (msz_le_of _ _ ?_)
    have h1 : Nat.size 1 ≤ L + 1 := by simp
    refine size_append_le _ _ _ (size_p4_le _ _ _ _ _ (by omega) (by omega) h1 (by simp)) (msz_le_of _ _ ?_)
    refine size_append_le _ _ _ (size_q11_le _ _ _ _ _ (by simp) (by simp) (by simp) (by simp)) (msz_le_of _ _ ?_)
    exact size_append_le _ _ _ (size_g3_le _ _ _ (by simp) (by simp))
      (msz_le_of _ _ (size_p4_le _ _ _ _ _ (by simp) (by simp) (by simp) (by simp)))
  have hWimpl := Impl.rename wMap_inj k b₀ (walkRS baseRS o) (Fin.append (reg (walkH Cn Cd kn kd s.i 1 0)
      (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0) (p4 0 0 0 0)) σin) (by
    rw [append_comp_wMap]
    exact walkRS_impl k _ baseRS o σin ho base hmass Kb cb e₁ hbase hb1 Cn Cd kn kd hkd0 hCd0 hCC hC2 s.C hC hcopC L
      (by omega) (by omega) (by omega) (by omega) hc1 s.i b₀ (by omega) he he')
  rw [hk] at hWimpl
  rw [(RS.den_rename wMap_inj k 0 _ b₀ _).1, append_comp_wMap,
    walkRS_law k _ baseRS o σin ho base (fun b H => (hbase b).1 H) Cn Cd kn kd hkd0 hCd0 hCC s.C hC hcopC L s.i,
    hk, tsum_option]
  simp only [merge_wMap]
  -- the walk's own cost
  have hA := hWimpl.2
  -- the walk returned `none`
  have hYW : ((((L + 1) ^ 53 : ℕ)) : ℝ≥0∞) ≤ W := by
    have h1 := walk_Y_ge (L + Nat.log2 (max s.i ⌈s.k⌉₊)) s.C he'
    have h2 : (((L + 1) ^ 53 : ℕ) : ℝ≥0∞) ≤ (((L + Nat.log2 (max s.i ⌈s.k⌉₊) + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast Nat.pow_le_pow_left (by omega) 53
    have h3 := walkBody_cost_eq e base hmass s.C s.k L s.i
    have h4 := cost_iter_ge e s.i (walkBody base s.C s.k L)
    refine h2.trans (h1.trans ?_)
    refine le_trans ?_ h4
    rw [h3]; exact le_add_self
  have hN : (withTest k b₀ (.var (Fin.castAdd ab (vP 2)))
      (.ite (tW ab 19) (.seq (detR phSetPow) (.seq (powR ab) (.ite (tQ ab 10) (phAccept ab) (detR phRej))))
        (detR phNone))
      (Fin.append (reg (walkEnc Cn Cd kn kd (.inr none)) (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0)
        (p4 0 0 0 0)) σin)).cost 0 ≤ (KPN k b₀ m : ℝ≥0∞) * W := by
    have h1 := phaseNone_cost k b₀ baseRS o σin Cn Cd kn kd en ed (L + 1) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
    refine h1.trans ?_
    have h2 : 110 * opc k (max (max b₀ m) (16 * (L + 1) + 40)) ≤ KPN k b₀ m * (L + 1) ^ 53 := by
      have h3 := opc_le_KR k (max b₀ m) (16 * (L + 1) + 40)
      have h4 : (16 * (L + 1) + 40 + 1) ^ 53 ≤ 57 ^ 53 * (L + 1) ^ 53 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 53
      unfold KPN
      calc 110 * opc k (max (max b₀ m) (16 * (L + 1) + 40))
          ≤ 110 * (KR k (max b₀ m) * (57 ^ 53 * (L + 1) ^ 53)) :=
            Nat.mul_le_mul_left 110 (h3.trans (Nat.mul_le_mul_left _ h4))
        _ = 110 * 57 ^ 53 * KR k (max b₀ m) * (L + 1) ^ 53 := by ring
    calc ((110 * opc k (max (max b₀ m) (16 * (L + 1) + 40)) : ℕ) : ℝ≥0∞)
        ≤ ((KPN k b₀ m * (L + 1) ^ 53 : ℕ) : ℝ≥0∞) := by exact_mod_cast h2
      _ = (KPN k b₀ m : ℝ≥0∞) * (((L + 1) ^ 53 : ℕ) : ℝ≥0∞) := by push_cast; ring
      _ ≤ _ := by gcongr
  -- the coin `R`
  set q : ℚ := 1 / (1 + s.ε / 2) with hq_def
  have hq : (((2 * ed : ℕ) : ℚ) / ((2 * ed + en : ℕ) : ℚ)) = q := by
    rw [hq_def, ← hε]; push_cast
    have : (ed : ℚ) ≠ 0 := by exact_mod_cast hed0.ne'
    field_simp
  have hc₁ := size_powD_le en ed hed0 hcopε q hq
  have s2ed : Nat.size (2 * ed) ≤ L + 1 := (size_two_mul_le ed).trans (by omega)
  have sD : Nat.size (2 * ed + en) ≤ L + 2 := (size_add_le' _ _).trans (by omega)
  have sx1 : Nat.size (Cn * (2 * ed + en)) ≤ 2 * L + 2 := (size_mul_le' _ _).trans (by omega)
  have sy1 : Nat.size (2 * Cd * ed) ≤ 2 * L + 1 := (size_mul_le' _ _).trans (by have := size_two_mul_le Cd; omega)
  have s2kn : Nat.size (2 * kn) ≤ L + 1 := (size_two_mul_le kn).trans (by omega)
  have hsub : Nat.size (Cn - Cd) ≤ L := (Nat.size_le_size (Nat.sub_le _ _)).trans (by omega)
  have hpowj : ∀ j, 1 ≤ j → Impl ((powR ab).den k b₀ (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0)
      (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) j 0) (g3 0 0) (p4 0 0 0 0)) σin))
      (inflate (L + Nat.log2 j) (bernoulliPow q j)) (fun B => Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0
        0 0 0) (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) 0 B.toNat) (g3 0 0) (p4 0 0 0 0)) σin)
      (2 * (KP0 k b₀ m : ℝ≥0∞)) e := by
    intro j hj
    have hmsz : mszOut (qMap ab) (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0)
        (q11 (2 * ed) (2 * ed + en) j 0) (g3 0 0) (p4 0 0 0 0)) σin) ≤ max m (L + Nat.size j + 3) := by
      refine (mszOut_le_msz _).trans (msz_le_of _ _ (size_append_le _ _ _ ?_ (le_max_left _ _)))
      intro i
      refine le_trans ?_ (le_max_right _ _)
      revert i
      refine size_reg_le _ _ _ _ _ _ (size_hw_le _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_q11_le _ _ _ _ _ ?_ ?_ ?_ ?_) (size_g3_le _ _ _ ?_ ?_)
        (size_p4_le _ _ _ _ _ ?_ ?_ ?_ ?_)
      all_goals first | (rw [Nat.size_zero]; exact Nat.zero_le _) | (rw [Nat.size_one]; omega) | omega
    have h0 := powRS_bernoulliPow k (max b₀ (mszOut (qMap ab) (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0
      0 0 0) (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) j 0) (g3 0 0) (p4 0 0 0 0)) σin))) (2 * ed) (2 * ed + en) q
      (by omega) (by omega) hq 1 hc₁ j hj (e := 107) le_rfl
    have hK' : 5 * KPow k (max b₀ (mszOut (qMap ab) (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0)
        (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) j 0) (g3 0 0) (p4 0 0 0 0)) σin))) 1 * 2 ≤
        KP0 k b₀ m * (L + Nat.log2 j + 1) ^ 53 := by
      have e1 : KR k (max b₀ (mszOut (qMap ab) (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0)
          (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) j 0) (g3 0 0) (p4 0 0 0 0)) σin))) ≤
          KR k (max b₀ m) * (5 ^ 53 * (L + Nat.log2 j + 1) ^ 53) := by
        refine (KR_mono (show _ ≤ max (max b₀ m) (L + Nat.size j + 3) by omega)).trans
          ((KR_max_le k _ _).trans (Nat.mul_le_mul_left _ ?_))
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by have := size_le_log2_succ j; omega) 53
      unfold KPow KP0
      simp only [show (1 + 3 : ℕ) = 4 from rfl]
      generalize KR k (max b₀ (mszOut (qMap ab) (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0)
        (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) j 0) (g3 0 0) (p4 0 0 0 0)) σin))) = r at e1
      generalize KR k (max b₀ m) = r₁ at e1
      generalize (L + Nat.log2 j + 1) ^ 53 = P at e1
      generalize (5 : ℕ) ^ 53 = F at e1
      generalize (2 : ℕ) ^ 107 = T
      generalize (4 : ℕ) ^ 107 = U
      calc 5 * (143 * r * T * U) * 2 = (1430 * T * U) * r := by ring
        _ ≤ (1430 * T * U) * (r₁ * (F * P)) := Nat.mul_le_mul_left _ e1
        _ = 10 * 143 * T * U * F * r₁ * P := by ring
    have hK : 5 * (KPow k (max b₀ (mszOut (qMap ab) (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0)
        (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) j 0) (g3 0 0) (p4 0 0 0 0)) σin))) 1 : ℝ≥0∞) * (1 + 1) ≤
        (KP0 k b₀ m : ℝ≥0∞) * (((L + Nat.log2 j + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
      rw [show (1 + 1 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) by norm_num, ← Nat.cast_ofNat (R := ℝ≥0∞) (n := 5)]
      exact_mod_cast hK'
    have h1 := Impl.inflate_right (h0.mono_K hK) (by omega : 53 + 107 ≤ e) (one_le_bernoulliPow_cost q j hj 107)
    have h2 := Impl.rename qMap_inj k b₀ powRS (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0)
      (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) j 0) (g3 0 0) (p4 0 0 0 0)) σin)
      (by rw [append_comp_qMap, ← powIn_eq]; exact h1)
    have hF : (fun B => merge (qMap ab) (Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0)
        (p4 en ed 1 0) (q11 (2 * ed) (2 * ed + en) j 0) (g3 0 0) (p4 0 0 0 0)) σin) (powOut (2 * ed) (2 * ed + en) B)) =
        (fun B => Fin.append (reg (hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 0 0) (p4 en ed 1 0)
          (q11 (2 * ed) (2 * ed + en) 0 B.toNat) (g3 0 0) (p4 0 0 0 0)) σin) := by
      funext B; rw [merge_qMap, powOut_eq]
    rw [hF] at h2
    exact h2
  -- one exit
  have hT : ∀ j, (huberWalk base s.C s.k L s.i).dist (some j) ≠ 0 →
      (withTest k b₀ (.var (Fin.castAdd ab (vP 2)))
        (.ite (tW ab 19) (.seq (detR phSetPow) (.seq (powR ab) (.ite (tQ ab 10) (phAccept ab) (detR phRej))))
          (detR phNone))
        (Fin.append (reg (walkEnc Cn Cd kn kd (.inr (some j))) (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0)
          (p4 0 0 0 0)) σin)).cost 0 ≤
        ((KPS k b₀ m : ℝ≥0∞) + 2 * KP0 k b₀ m) * (inflate (L + Nat.log2 j) (bernoulliPow q j)).cost e +
          2 * KP0 k b₀ m := by
    intro j hjd
    have hj : 1 ≤ j := by
      by_contra hj0
      have : j = 0 := by omega
      subst this
      exact hjd (huberWalk_dist_some base s.C s.k L s.i 0 (by push_cast; linarith))
    set X := 2 * (L + Nat.size j) + 8 with hX
    have h1 := phaseSome_cost k b₀ σin Cn Cd kn kd en ed j X hCn0 hen0 hed0 hkn0 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (inflate (L + Nat.log2 j) (bernoulliPow q j)) (2 * (KP0 k b₀ m : ℝ≥0∞)) (hpowj j hj)
    have h2 : 1110 * (X + 1) * opc k (max (max b₀ m) (16 * X + 40)) ≤ KPS k b₀ m * (L + Nat.log2 j + 1) ^ 54 := by
      have hsj := size_le_log2_succ j
      have h3 := opc_le_KR k (max b₀ m) (16 * X + 40)
      have h4 : (16 * X + 40 + 1) ^ 53 ≤ 201 ^ 53 * (L + Nat.log2 j + 1) ^ 53 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) 53
      have h5 : X + 1 ≤ 11 * (L + Nat.log2 j + 1) := by omega
      unfold KPS
      calc 1110 * (X + 1) * opc k (max (max b₀ m) (16 * X + 40))
          ≤ 1110 * (11 * (L + Nat.log2 j + 1)) * (KR k (max b₀ m) * (201 ^ 53 * (L + Nat.log2 j + 1) ^ 53)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h5) (h3.trans (Nat.mul_le_mul_left _ h4))
        _ = 1110 * 11 * 201 ^ 53 * KR k (max b₀ m) * (L + Nat.log2 j + 1) ^ 54 := by
          rw [show (L + Nat.log2 j + 1) ^ 54 = (L + Nat.log2 j + 1) ^ 53 * (L + Nat.log2 j + 1) from pow_succ _ 53]
          generalize (L + Nat.log2 j + 1) ^ 53 = P
          generalize (201 : ℕ) ^ 53 = F
          generalize KR k (max b₀ m) = r
          ring
    have h6 : (((L + Nat.log2 j + 1) ^ 54 : ℕ) : ℝ≥0∞) ≤ (inflate (L + Nat.log2 j) (bernoulliPow q j)).cost e := by
      refine le_trans ?_ (cost_inflate_ge e 54 (L + Nat.log2 j) (by omega) (bernoulliPow q j))
      exact le_mul_of_one_le_right zero_le (one_le_bernoulliPow_cost q j hj _)
    have hwe : walkEnc Cn Cd kn kd (.inr (some j)) = hw (Cn - Cd) Cn Cn Cd kn kd 0 j 0 0 0 1 0 := rfl
    rw [hwe]
    refine h1.trans ?_
    calc ((1110 * (X + 1) * opc k (max (max b₀ m) (16 * X + 40)) : ℕ) : ℝ≥0∞) +
          2 * (KP0 k b₀ m : ℝ≥0∞) * ((inflate (L + Nat.log2 j) (bernoulliPow q j)).cost e + 1)
        ≤ (KPS k b₀ m : ℝ≥0∞) * (inflate (L + Nat.log2 j) (bernoulliPow q j)).cost e +
          2 * (KP0 k b₀ m : ℝ≥0∞) * ((inflate (L + Nat.log2 j) (bernoulliPow q j)).cost e + 1) := by
          gcongr
          calc ((1110 * (X + 1) * opc k (max (max b₀ m) (16 * X + 40)) : ℕ) : ℝ≥0∞)
              ≤ ((KPS k b₀ m * (L + Nat.log2 j + 1) ^ 54 : ℕ) : ℝ≥0∞) := by exact_mod_cast h2
            _ = (KPS k b₀ m : ℝ≥0∞) * (((L + Nat.log2 j + 1) ^ 54 : ℕ) : ℝ≥0∞) := by rw [Nat.cast_mul]
            _ ≤ _ := by gcongr
      _ = _ := by
          generalize (inflate (L + Nat.log2 j) (bernoulliPow q j)).cost e = c
          generalize (KPS k b₀ m : ℝ≥0∞) = D
          generalize (KP0 k b₀ m : ℝ≥0∞) = F
          ring
  -- the sum over the exits
  set Rc : ℕ → ℝ≥0∞ := fun j => (inflate (L + Nat.log2 j) (bernoulliPow q j)).cost e with hRc
  set S := ∑' j, (huberWalk base s.C s.k L s.i).dist (some j) * Rc j with hS
  have hmass1 : ∑' j, (huberWalk base s.C s.k L s.i).dist (some j) ≤ 1 := by
    have := mass_le_one (huberWalk base s.C s.k L s.i)
    rw [mass, tsum_option] at this
    exact le_trans le_add_self this
  have hsum : ∑' j, (huberWalk base s.C s.k L s.i).dist (some j) *
      (withTest k b₀ (.var (Fin.castAdd ab (vP 2)))
        (.ite (tW ab 19) (.seq (detR phSetPow) (.seq (powR ab) (.ite (tQ ab 10) (phAccept ab) (detR phRej))))
          (detR phNone))
        (Fin.append (reg (walkEnc Cn Cd kn kd (.inr (some j))) (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0)
          (p4 0 0 0 0)) σin)).cost 0 ≤ ((KPS k b₀ m : ℝ≥0∞) + 2 * KP0 k b₀ m) * S + 2 * KP0 k b₀ m := by
    calc _ ≤ ∑' j, (huberWalk base s.C s.k L s.i).dist (some j) *
          (((KPS k b₀ m : ℝ≥0∞) + 2 * KP0 k b₀ m) * Rc j + 2 * KP0 k b₀ m) := by
          refine ENNReal.tsum_le_tsum fun j => ?_
          by_cases hjd : (huberWalk base s.C s.k L s.i).dist (some j) = 0
          · rw [hjd, zero_mul, zero_mul]
          · gcongr; exact hT j hjd
      _ = ((KPS k b₀ m : ℝ≥0∞) + 2 * KP0 k b₀ m) * S +
          2 * KP0 k b₀ m * ∑' j, (huberWalk base s.C s.k L s.i).dist (some j) := by
          rw [hS, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
          exact tsum_congr fun j => by ring
      _ ≤ ((KPS k b₀ m : ℝ≥0∞) + 2 * KP0 k b₀ m) * S + 2 * KP0 k b₀ m * 1 := by gcongr
      _ = _ := by rw [mul_one]
  have hnone : (huberWalk base s.C s.k L s.i).dist none *
      (withTest k b₀ (.var (Fin.castAdd ab (vP 2)))
        (.ite (tW ab 19) (.seq (detR phSetPow) (.seq (powR ab) (.ite (tQ ab 10) (phAccept ab) (detR phRej))))
          (detR phNone))
        (Fin.append (reg (walkEnc Cn Cd kn kd (.inr none)) (p4 en ed 1 0) (q11 0 0 0 0) (g3 0 0)
          (p4 0 0 0 0)) σin)).cost 0 ≤ (KPN k b₀ m : ℝ≥0∞) * W :=
    le_trans (mul_le_of_le_one_left zero_le (dist_le_one _ _)) hN
  calc _ ≤ KWalk Kb cb k b₀ m * (W + 1) + ((KPN k b₀ m : ℝ≥0∞) * W +
        (((KPS k b₀ m : ℝ≥0∞) + 2 * KP0 k b₀ m) * S + 2 * KP0 k b₀ m)) := add_le_add hA (add_le_add hnone hsum)
    _ ≤ KPhase Kb cb k b₀ m * (W + S + 1) := by
        unfold KPhase
        generalize KWalk Kb cb k b₀ m = A at *
        generalize (KPN k b₀ m : ℝ≥0∞) = B
        generalize (KPS k b₀ m : ℝ≥0∞) = D
        generalize (KP0 k b₀ m : ℝ≥0∞) = F
        calc A * (W + 1) + (B * W + ((D + 2 * F) * S + 2 * F))
            ≤ A * (W + 1) + (B * W + ((D + 2 * F) * S + 2 * F)) + (A * S + B * S + B + D * W + D + 2 * F * W) :=
              le_self_add
          _ = (A + B + D + 2 * F) * (W + S + 1) := by ring

end Comp
end
end RM
end RegularSampling
