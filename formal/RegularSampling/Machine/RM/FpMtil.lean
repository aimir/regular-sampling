/-
  Certified numerics on the machine: `M̃` of `F_p` as a fraction of integers (layout `HS 96 24`).

  With the weights `w_j = a_j / b` (`a` in array `6`, `b` in `42`) and the degrees `y` (array `0`):
  `M̃ = Mn/Md` (`mtil_eq`) with `Mn = ∏_{i<k} (b² + a_i a_k) · ∏_j b^{y_j}` and `Md = ∏_{i<k} b² · ∏_j a_j^{y_j}`,
  factor by factor `(b² + a_i a_k)/b² = 1 + w_i w_k` and `b^{y_j}/a_j^{y_j} = w_j^{−y_j}`. The block `mtilP` writes
  `Mn` (`64`) and `Md` (`65`).
-/
import RegularSampling.Machine.RM.FpSqrt

namespace RegularSampling

namespace RM

namespace HL

open Num Finset

/-! ### Math -/

/-- The numerator of `M̃`. -/
def mnN (m : ℕ) (a y : ℕ → ℕ) (b : ℕ) : ℕ :=
  (∏ i ∈ range m, ∏ k ∈ range m, if i < k then b * b + a i * a k else 1) * ∏ j ∈ range m, b ^ y j

/-- The denominator of `M̃`. -/
def mdN (m : ℕ) (a y : ℕ → ℕ) (b : ℕ) : ℕ :=
  (∏ i ∈ range m, ∏ k ∈ range m, if i < k then b * b else 1) * ∏ j ∈ range m, a j ^ y j

theorem mdN_pos {m : ℕ} {a y : ℕ → ℕ} {b : ℕ} (hb : 0 < b) (ha : ∀ j < m, 0 < a j) : 0 < mdN m a y b := by
  unfold mdN
  refine Nat.mul_pos (prod_pos fun i _ => prod_pos fun k _ => ?_) (prod_pos fun j hj => ?_)
  · split_ifs <;> positivity
  · exact pow_pos (ha j (mem_range.1 hj)) _

/-- **`M̃` as a fraction of integers.** -/
theorem mtil_eq {m : ℕ} (a y : ℕ → ℕ) {b : ℕ} (hb : 0 < b) :
    MtilQ (fun j : Fin m => y j) (fun j => (a j : ℚ) / b) = (mnN m a y b : ℚ) / (mdN m a y b : ℚ) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  unfold MtilQ mnN mdN
  push_cast
  rw [mul_div_mul_comm, ← prod_div_distrib, ← prod_div_distrib]
  congr 1
  · rw [prod_filter, Fintype.prod_prod_type, ← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_div_distrib, ← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun k _ => ?_
    by_cases h : i < k
    · have hadj : (IM.completeHost m).adj i k = true := by simp [IM.completeHost, ne_of_lt h]
      rw [if_pos ⟨h, hadj⟩, if_pos (Fin.lt_def.1 h), if_pos (Fin.lt_def.1 h)]
      field_simp
    · rw [if_neg (fun h' => h h'.1), if_neg (fun h' => h (Fin.lt_def.2 h')),
        if_neg (fun h' => h (Fin.lt_def.2 h')), div_one]
  · rw [← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun j _ => ?_
    rw [inv_div, div_pow]

/-! ### Expressions -/

/-- `∏_{i<k} f(i, k)` with `i` the outer local, `k` the inner. -/
def pairsE (f : E) : E := qP (qv 0) (qP (qv 0) (qI (ql (qL 1) (qL 0)) f (qc 1)))
/-- `Mn`. -/
def mnE : E := qm (pairsE (qa (qm (qv 42) (qv 42)) (qm (qg 6 (qL 1)) (qg 6 (qL 0)))))
  (qP (qv 0) (qP (qg 0 (qL 0)) (qv 42)))
/-- `Md`. -/
def mdE : E := qm (pairsE (qm (qv 42) (qv 42))) (qP (qv 0) (qP (qg 0 (qL 0)) (qg 6 (qL 1))))

/-- The context of the `M̃` block. -/
structure MtCtx (m : ℕ) (a y : ℕ → ℕ) (b : ℕ) (σ : St 96 24) : Prop where
  h0 : σ.s 0 = m
  h42 : σ.s 42 = b
  ha : ∀ j < m, σ.A 6 j = a j
  hy : ∀ j < m, σ.A 0 j = y j

section Vals

variable {ρ : List ℤ} {σ : St 96 24} {m : ℕ} {a y : ℕ → ℕ} {b : ℕ}

theorem ev_pairsE {f : E} {F : ℕ → ℕ → ℤ} (h0 : σ.s 0 = m)
    (hf : ∀ i < m, ∀ k < m, f.ev ((k : ℤ) :: (i : ℤ) :: ρ) σ = F i k) :
    (pairsE f).ev ρ σ = ∏ i ∈ range m, ∏ k ∈ range m, if i < k then F i k else 1 := by
  simp only [pairsE, ev_qP, ev_qv, h0, Int.toNat_natCast]
  refine prod_congr rfl fun i hi => prod_congr rfl fun k hk => ?_
  simp only [ev_qI, ev_ql, ev_qL, ev_qc, List.getD_cons_zero, List.getD_cons_succ, Nat.cast_lt]
  by_cases h : i < k
  · rw [if_pos h, if_pos one_ne_zero, if_pos h, hf i (mem_range.1 hi) k (mem_range.1 hk)]
  · rw [if_neg h, if_neg (by simp), if_neg h]

theorem ev_mnE (C : MtCtx m a y b σ) : mnE.ev ρ σ = (mnN m a y b : ℤ) := by
  unfold mnE
  rw [ev_qm, ev_pairsE (F := fun i k => (b * b + a i * a k : ℕ)) C.h0 (fun i hi k hk => by
    simp only [ev_qa, ev_qm, ev_qv, ev_qg, ev_qL, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast,
      C.h42, C.ha i hi, C.ha k hk]; push_cast; ring)]
  simp only [ev_qP, ev_qv, ev_qg, ev_qL, List.getD_cons_zero, C.h0, Int.toNat_natCast, prod_const, card_range, mnN]
  push_cast
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [C.hy j (mem_range.1 hj), Int.toNat_natCast, C.h42]

theorem ev_mdE (C : MtCtx m a y b σ) : mdE.ev ρ σ = (mdN m a y b : ℤ) := by
  unfold mdE
  rw [ev_qm, ev_pairsE (F := fun _ _ => (b * b : ℕ)) C.h0 (fun i _ k _ => by
    simp only [ev_qm, ev_qv, C.h42]; push_cast; ring)]
  simp only [ev_qP, ev_qv, ev_qg, ev_qL, List.getD_cons_zero, List.getD_cons_succ, C.h0, Int.toNat_natCast, mdN]
  push_cast
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [C.hy j (mem_range.1 hj), Int.toNat_natCast]
  simp only [List.getD_cons_succ, List.getD_cons_zero, Int.toNat_natCast, C.ha j (mem_range.1 hj), prod_const,
    card_range]

end Vals

/-! ### Side conditions -/

/-- The size hypotheses of the `M̃` block. -/
structure MtB (m : ℕ) (a y : ℕ → ℕ) (b K μ L : ℕ) : Prop where
  hμ1 : 1 ≤ μ
  hKμ : K ≤ 2 ^ μ
  hmK : m ≤ K
  hmL : m ≤ L
  hb : b ≤ 2 ^ μ
  ha : ∀ j < m, a j ≤ 2 ^ μ
  hy : ∀ j < m, y j ≤ K

section Side

variable {ρ : List ℤ} {σ : St 96 24} {m : ℕ} {a y : ℕ → ℕ} {b K μ L : ℕ}

theorem Sd_pairsE (B : MtB m a y b K μ L) (C : MtCtx m a y b σ) {f : E}
    (hf : ∀ i < m, ∀ k < m, f.Sd L K μ ((k : ℤ) :: (i : ℤ) :: ρ) σ) : (pairsE f).Sd L K μ ρ σ := by
  have hm := B.hmK; have hK := B.hKμ
  have l1 : |(1 : ℤ)| ≤ 2 ^ μ := by rw [abs_one]; exact one_le_pow₀ (by norm_num)
  simp only [pairsE, Sd_qP, Sd_qv, ev_qv, C.h0, Int.toNat_natCast, Sd_qI, Sd_ql, Sd_qL, Sd_qc, true_and]
  exact ⟨leaf_nat (by omega), hm, fun i hi => ⟨leaf_nat (by omega), hm, fun k hk => ⟨fun _ => hf i hi k hk,
    fun _ => l1⟩⟩⟩

theorem Sd_mnE (B : MtB m a y b K μ L) (C : MtCtx m a y b σ) : mnE.Sd L K μ [] σ := by
  have hm := B.hmK; have hK := B.hKμ; have hmL := B.hmL
  unfold mnE
  rw [Sd_qm]
  refine ⟨Sd_pairsE B C fun i hi k hk => ?_, ?_⟩
  · simp only [Sd_qa, Sd_qm, Sd_qv, Sd_qg, Sd_qL, ev_qL, List.getD_cons_zero, List.getD_cons_succ, C.h42,
      Int.toNat_natCast, C.ha i hi, C.ha k hk, true_and]
    exact ⟨⟨leaf_nat B.hb, leaf_nat B.hb⟩, ⟨by positivity, by exact_mod_cast (show i < L by omega),
      leaf_nat (B.ha i hi)⟩, by positivity, by exact_mod_cast (show k < L by omega), leaf_nat (B.ha k hk)⟩
  · simp only [Sd_qP, Sd_qv, Sd_qg, Sd_qL, ev_qv, ev_qg, ev_qL, List.getD_cons_zero, C.h0, Int.toNat_natCast,
      true_and]
    refine ⟨leaf_nat (by omega), hm, fun j hj => ?_⟩
    rw [C.hy j hj, Int.toNat_natCast]
    exact ⟨⟨by positivity, by exact_mod_cast (show j < L by omega), leaf_nat (by have := B.hy j hj; omega)⟩,
      B.hy j hj, fun _ _ => by rw [C.h42]; exact leaf_nat B.hb⟩

theorem Sd_mdE (B : MtB m a y b K μ L) (C : MtCtx m a y b σ) : mdE.Sd L K μ [] σ := by
  have hm := B.hmK; have hK := B.hKμ; have hmL := B.hmL
  unfold mdE
  rw [Sd_qm]
  refine ⟨Sd_pairsE B C fun i hi k hk => ?_, ?_⟩
  · simp only [Sd_qm, Sd_qv, C.h42]; exact ⟨leaf_nat B.hb, leaf_nat B.hb⟩
  · simp only [Sd_qP, Sd_qv, Sd_qg, Sd_qL, ev_qv, ev_qg, ev_qL, List.getD_cons_zero, List.getD_cons_succ, C.h0,
      Int.toNat_natCast, true_and]
    refine ⟨leaf_nat (by omega), hm, fun j hj => ?_⟩
    rw [C.hy j hj, Int.toNat_natCast]
    exact ⟨⟨by positivity, by exact_mod_cast (show j < L by omega), leaf_nat (by have := B.hy j hj; omega)⟩,
      B.hy j hj, fun _ _ => ⟨by positivity, by exact_mod_cast (show j < L by omega),
        by rw [C.ha j hj]; exact leaf_nat (B.ha j hj)⟩⟩

end Side

/-! ### The program -/

/-- **The `M̃` block**: `Mn` (`64`), `Md` (`65`). -/
def mtilP : HS 96 24 := .seq (asgP 64 76 mnE) (asgP 65 76 mdE)

theorem mt_chk : mnE.gv 76 = true ∧ mnE.lc 0 = true ∧ 76 + mnE.dep ≤ 96 ∧ mnE.ni = true ∧
    mdE.gv 76 = true ∧ mdE.lc 0 = true ∧ 76 + mdE.dep ≤ 96 ∧ mdE.ni = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩ <;>
  simp [mnE, mdE, pairsE, qc, qI, ql, qP, qv, qL, qg, qa, qm, Ex.dep]

/-- The bounds on `O` for the `M̃` block. -/
structure MtO (K μ O : ℕ) : Prop where
  hn : (2 : ℤ) ^ (μ * mnE.WA K) < O
  hd : (2 : ℤ) ^ (μ * mdE.WA K) < O

/-- The operation count of the `M̃` block. -/
def mtS (K L : ℕ) : ℕ := (mnE.cb K L + 80) + (mdE.cb K L + 80)

/-- **The `M̃` block** computes `Mn` (`64`) and `Md` (`65`). -/
theorem mtilP_HT {O : ℕ} (hO1 : 1 ≤ O) {m : ℕ} {a y : ℕ → ℕ} {b K μ L : ℕ} (B : MtB m a y b K μ L) (HO : MtO K μ O)
    {R : St 96 24 → Prop} (hR : VStable {64, 65} R) (hRv : ∀ σ, R σ → MtCtx m a y b σ) :
    HT O L R mtilP (fun σ => R σ ∧ σ.s 64 = (mnN m a y b : ℤ) ∧ σ.s 65 = (mdN m a y b : ℤ)) (mtS K L) := by
  obtain ⟨ng, nl, nd, nn, dg, dl, dd, dn⟩ := mt_chk
  have a1 : HT O L R (asgP 64 76 mnE) (fun τ => R τ ∧ τ.s 64 = (mnN m a y b : ℤ)) (mnE.cb K L + 80) :=
    asg_HT hO1 76 K 76 64 mnE R R _ ng nl le_rfl nd
      (fun σ h => ⟨Ex.ok_of_sdW nn B.hμ1 (Ex.envB0 μ) B.hKμ (Sd_mnE B (hRv σ h)) (Ex.envZ0 μ) HO.hn,
        ev_mnE (hRv σ h), h⟩)
      (hR.asg 64 (by simp))
  have a2 : HT O L (fun τ => R τ ∧ τ.s 64 = (mnN m a y b : ℤ)) (asgP 65 76 mdE)
      (fun τ => (R τ ∧ τ.s 64 = (mnN m a y b : ℤ)) ∧ τ.s 65 = (mdN m a y b : ℤ)) (mdE.cb K L + 80) :=
    asg_HT hO1 76 K 76 65 mdE _ _ _ dg dl le_rfl dd
      (fun σ h => ⟨Ex.ok_of_sdW dn B.hμ1 (Ex.envB0 μ) B.hKμ (Sd_mdE B (hRv σ h.1)) (Ex.envZ0 μ) HO.hd,
        ev_mdE (hRv σ h.1), h⟩)
      (fun σ τ h hs hA => ⟨hR.asg 65 (by simp) σ τ h.1 hs hA, (hs 64 (by decide) (by decide)).trans h.2⟩)
  exact (HT.seq hO1 a1 a2).post fun τ h => ⟨h.1.1, h.1.2, h.2⟩

end HL

end RM

end RegularSampling
