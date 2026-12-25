/-
  M5, switching samplers: writing FB's output graph.

  After a successful run the output register receives `encA (fill v (graphOf π))`: for each entry `q = i n + j`, the
  bit is `A i j` if `i` or `j` is exposed (bits of `E`), and otherwise `[i ≠ j ∧ mult π i j > 0]` (the multiplicity
  from the stratum program's `multL`). Two nested counted loops keep `q`, `2^q`, `2^i`, `2^j` in the setup registers.
-/
import RegularSampling.Full.FBRun

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

theorem msz_topR_le {V n d E A o r f c x8 x9 x10 x11 x12 x13 : ℕ}
    (h : ∀ u ∈ [n, d, E, A, o, r, f, c, x8, x9, x10, x11, x12, x13], u ≤ V) :
    msz (topR n d E A o r f c x8 x9 x10 x11 x12 x13) ≤ Nat.size V := by
  apply msz_le_size_of_le
  intro k'
  fin_cases k' <;> simp only [topR] <;> exact h _ (by simp)

/-- Closing register bounds of small records, the top registers included. -/
macro "rtac'" : tactic => `(tactic| ((first | with_reducible apply msz_topR_le | with_reducible apply msz_eS_le | with_reducible apply msz_sS_le |
  with_reducible apply msz_dS_le') <;>
  simp only [List.forall_mem_cons, and_true] <;> (repeat' apply And.intro) <;>
  (first | with_reducible exact Nat.zero_le _ | with_reducible assumption | omega | simp)))

/-- Closing register bounds of step states, matching hypotheses syntactically. -/
macro "utac'" : tactic => `(tactic| (apply msz_uS_tx_le <;> simp only [List.forall_mem_cons, and_true] <;>
  (repeat' apply And.intro) <;> (first | with_reducible exact Nat.zero_le _ | with_reducible assumption | omega | simp)))

/-- Closing register bounds of FB-part states. -/
macro "nbtac'" : tactic => `(tactic| (refine msz_nb_le _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ <;> [rtac'; rtac'; rtac'; rtac'; utac']))

/-- Closing equalities of FB-part states, the top and setup records included. -/
macro "nbsimp'" : tactic => `(tactic| ((try simp only [nb_TB, nb_QB, nb_AB, nb_PB, nb_SB, nb_uTB, nb_uQB, nb_uAB, nb_uPB,
  nb_uSB, eS_0, eS_1, eS_2, eS_3, eS_4, eS_5, eS_6, eS_7, eS_u0, eS_u1, eS_u2, eS_u3, eS_u4, eS_u5, eS_u6, eS_u7, dS_0, dS_1, dS_2, dS_3, dS_4, dS_5, dS_6, dS_7, dS_8, dS_9, dS_10, dS_11, dS_12, dS_13, dS_14, dS_15, dS_u0, dS_u1, dS_u2, dS_u3, dS_u4, dS_u5, dS_u6, dS_u7, dS_u8, dS_u9, dS_u10, dS_u11, dS_u12, dS_u13, dS_u14, dS_u15, sS_0, sS_1, sS_2, sS_3, sS_4, sS_5, sS_6, sS_7, sS_8, sS_9, sS_10, sS_11, sS_12, sS_13, sS_14, sS_15, sS_16, sS_17, sS_18, sS_19, sS_20, sS_21, sS_22, sS_23, sS_u0, sS_u1, sS_u2, sS_u3, sS_u4, sS_u5, sS_u6, sS_u7, sS_u8, sS_u9, sS_u10, sS_u11, sS_u12, sS_u13, sS_u14, sS_u15, sS_u16, sS_u17, sS_u18, sS_u19, sS_u20, sS_u21, sS_u22, sS_u23, topR_0, topR_1, topR_2, topR_3, topR_4, topR_5, topR_6, topR_7, topR_8, topR_9, topR_10, topR_11, topR_12, topR_13, topR_u0, topR_u1, topR_u2, topR_u3, topR_u4, topR_u5, topR_u6, topR_u7, topR_u8, topR_u9, topR_u10, topR_u11, topR_u12, topR_u13, ev_eval, ec_eval, emul_eval, eadd_eval, eeqz_eval, ele_eval]) <;>
  (try usimp) <;> (try rfl)))

section Out

variable {n : ℕ} (D : DegSeq n) (v : RegNode n) (π : D.Pairing)

/-- The output's entry `(i, j)`: the filled graph's adjacency. -/
def fillN (i j : ℕ) : ℕ := if h : i < n ∧ j < n then (v.fill (D.graphOf π) ⟨i, h.1⟩ ⟨j, h.2⟩).toNat else 0

/-- The output accumulated over the first `q` entries. -/
def accq (q : ℕ) : ℕ := ∑ r ∈ Finset.range q, fillN D v π (r / n) (r % n) * 2 ^ r

theorem accq_succ (q : ℕ) : accq D v π (q + 1) = accq D v π q + fillN D v π (q / n) (q % n) * 2 ^ q := by
  unfold accq; rw [Finset.sum_range_succ]

theorem accq_full : accq D v π (n * n) = encA (v.fill (D.graphOf π)) := by
  unfold accq encA
  refine Finset.sum_congr rfl fun t ht => ?_
  have h := Finset.mem_range.1 ht
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  unfold fillN
  rw [dif_pos ⟨Nat.div_lt_of_lt_mul h, Nat.mod_lt _ hn⟩, dif_pos h]

theorem fillN_le (i j : ℕ) : fillN D v π i j ≤ 1 := by
  unfold fillN; split_ifs
  · exact Bool.toNat_le _
  · exact Nat.zero_le _

theorem accq_lt : ∀ q, accq D v π q < 2 ^ q
  | 0 => by simp [accq]
  | q + 1 => by
    rw [accq_succ, pow_succ]
    have := accq_lt q
    have := fillN_le D v π (q / n) (q % n)
    have : fillN D v π (q / n) (q % n) * 2 ^ q ≤ 2 ^ q := by nlinarith
    omega

theorem div_mod_ij {i j : ℕ} (hj : j < n) : (i * n + j) / n = i ∧ (i * n + j) % n = j := by
  have hn : 0 < n := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hj, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

theorem mcnt_eq_OWD (u w : ℕ) :
    mcnt D.M (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) u w = D.multN π u w := mcnt_eq D π u w

open Classical in
/-- **The output bit**, from the registers. -/
theorem bit_val {i j : ℕ} (hi : i < n) (hj : j < n) :
    (decide ((encE v.E / 2 ^ i % 2 + encE v.E / 2 ^ j % 2) ≠ 0)).toNat * (encA v.A / 2 ^ (i * n + j) % 2) +
      (1 - (decide ((encE v.E / 2 ^ i % 2 + encE v.E / 2 ^ j % 2) ≠ 0)).toNat) *
        ((decide (D.multN π i j ≠ 0)).toNat * ((decide (i < j)).toNat + (decide (j < i)).toNat)) =
      fillN D v π i j := by
  have hEi := encE_bit v.E ⟨i, hi⟩
  have hEj := encE_bit v.E ⟨j, hj⟩
  have hA := encA_bit v.A ⟨i, hi⟩ ⟨j, hj⟩
  simp only at hEi hEj hA
  rw [hEi, hEj, hA]
  unfold fillN
  rw [dif_pos ⟨hi, hj⟩]
  simp only [RegNode.fill, DegSeq.graphOf, DegSeq.mult_eq_multN]
  by_cases h1 : (⟨i, hi⟩ : Fin n) ∈ v.E <;> by_cases h2 : (⟨j, hj⟩ : Fin n) ∈ v.E <;>
    simp only [h1, h2, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false, true_or, or_true, or_false,
      if_true, if_false] <;>
    (try (cases v.A ⟨i, hi⟩ ⟨j, hj⟩ <;> simp)) <;>
    (by_cases h3 : D.multN π i j = 0 <;> rcases lt_trichotomy i j with h4 | h4 | h4 <;>
      first | (simp [h3, h4, h4.ne, not_lt.2 h4.le, Fin.ext_iff, Nat.pos_iff_ne_zero]; done) | (subst h4; simp [h3, Fin.ext_iff]; done) |
        (simp [h3, h4, h4.ne', not_lt.2 h4.le, Fin.ext_iff, Nat.pos_iff_ne_zero]; done))

/-- The output bit as an expression. -/
def bitE : RM.LE NB := eadd (emul (epos (eadd (emod (ediv (ev (TB 2)) (ev (AB 3))) (ec 2)) (emod (ediv (ev (TB 2)) (ev (AB 4))) (ec 2)))) (emod (ediv (ev (TB 3)) (ev (AB 2))) (ec 2))) (emul (esub (ec 1) (epos (eadd (emod (ediv (ev (TB 2)) (ev (AB 3))) (ec 2)) (emod (ediv (ev (TB 2)) (ev (AB 4))) (ec 2))))) (emul (epos (ev (SB (L 15)))) (eadd (elt (ev (AB 0)) (ev (AB 1))) (elt (ev (AB 1)) (ev (AB 0))))))

/-- One entry: the multiplicity, the bit, the accumulation, the next column. -/
def innerB : LS NB :=
  .seq (.assign (SB (L 19)) (ev (AB 0))) (.seq (.assign (SB (L 20)) (ev (AB 1))) (.seq ((multL.rename L).rename SB)
    (.seq (.assign (AB 5) bitE) (.seq (.assign (TB 4) (eadd (ev (TB 4)) (emul (ev (AB 5)) (ev (AB 2)))))
    (.seq (.assign (AB 5) (ec 0)) (.seq ((stClr1.rename L).rename SB) (.seq (.assign (AB 1) (eadd (ev (AB 1)) (ec 1)))
    (.seq (.assign (AB 4) (emul (ev (AB 4)) (ec 2))) (.assign (AB 2) (emul (ev (AB 2)) (ec 2)))))))))))

variable (d c : ℕ)

/-- The state before entry `(i, j)`. -/
def finS (i j : ℕ) : Fin NB → ℕ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))

variable (hdn : d ≤ n) (hc : c ≤ 1)
include hdn hc

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem run_innerB {i j : ℕ} (hi : i < n) (hj : j < n) :
    LS.Run innerB (finS D v π d c i j) (finS D v π d c i (j + 1)) (1000 + D.M * (36 * D.M + 200)) (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hpaπ := hpa π
  have hVS := VS_le_VR D.M n
  have hS : ∀ {k : ℕ}, k ≤ n * n → 2 ^ k ≤ VR D.M n := fun hk =>
    ((Nat.pow_le_pow_right (by norm_num) hk).trans (le_VS le_rfl (by nlinarith [cube_ge n]))).trans hVS
  have hq : i * n + j + 1 ≤ n * n := by nlinarith
  have hn1 : n ≤ VR D.M n := by omega
  have hd1 : d ≤ VR D.M n := by omega
  have hE1 : encE v.E ≤ VR D.M n := (encE_lt v.E).le.trans ((Nat.pow_le_pow_right (by norm_num) (by nlinarith)).trans (hS le_rfl))
  have hA1 : encA v.A ≤ VR D.M n := (encA_lt v.A).le.trans (hS le_rfl)
  have hc1 : c ≤ VR D.M n := by omega
  have hacc : accq D v π (i * n + j) ≤ VR D.M n := (accq_lt D v π _).le.trans (hS (by omega))
  have hbit := fillN_le D v π i j
  have hacc1 : accq D v π (i * n + j) + fillN D v π i j * 2 ^ (i * n + j) ≤ VR D.M n := by
    have := accq_succ D v π (i * n + j); rw [(div_mod_ij hj).1, (div_mod_ij hj).2] at this
    rw [← this]; exact (accq_lt D v π _).le.trans (hS hq)
  have hpq : 2 ^ (i * n + j) ≤ VR D.M n := hS (by omega)
  have hpq2 : 2 ^ (i * n + j) * 2 ≤ VR D.M n := by rw [← pow_succ]; exact hS hq
  have hpi : 2 ^ i ≤ VR D.M n := hS (by nlinarith)
  have hpj : 2 ^ j ≤ VR D.M n := hS (by nlinarith)
  have hpj2 : 2 ^ j * 2 ≤ VR D.M n := by rw [← pow_succ]; exact hS (by nlinarith)
  have hi1 : i ≤ VR D.M n := by omega
  have hj1 : j ≤ VR D.M n := by omega
  have hj2 : j + 1 ≤ VR D.M n := by omega
  have hmc : mcnt D.M (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j ≤ VR D.M n := (mcnt_le _ _ _ _ _ _ _).trans (by omega)
  have hsc : scSel (prM (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 D.M ≤ VR D.M n := (scSel_le _ _ _).trans (by omega)
  have hbit1 : fillN D v π i j ≤ VR D.M n := by omega
  have hVT : VT D.M n ≤ VR D.M n := (VT_le_VU D.M n).trans hVU
  have hpaT : arr (D.M + 1) (D.pext π) D.M ≤ VT D.M n := by
    have hg1 : ∀ s < D.M, D.pext π s < D.M + 1 := fun s hs => by have := pext_lt' D π s hs; omega
    exact arr_le_VT hg1
  have hiT : i ≤ VT D.M n := (show i ≤ D.M + n + 2 by omega).trans (le_VT le_rfl)
  have hjT : j ≤ VT D.M n := (show j ≤ D.M + n + 2 by omega).trans (le_VT le_rfl)
  have hMT : D.M ≤ VT D.M n := le_VT (by omega)
  have hmcT : mcnt D.M (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j ≤ VT D.M n := (mcnt_le _ _ _ _ _ _ _).trans hMT
  have hscT : scSel (prM (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 D.M ≤ VT D.M n := (scSel_le _ _ _).trans hMT
  unfold finS
  have c1 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (SB (L 19)) (ev (AB 0)) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (i) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have c2 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (SB (L 20)) (ev (AB 1)) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (i) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (i) (j) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have hm0 := ((run_multL (m := D.M) (nv := n) (pa := arr (D.M + 1) (D.pext π) D.M) (ow := OWD D) (lc := 0) (bad := 0) (dbl := 0) (i2 := 0)
    (c2 := 0) (r2 := 0) (s2 := 0) (b2 := 0) (i1 := 0) (c1 := 0) (s1 := 0) (u := i) (w := j) (nn := 0)
    (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> first | exact Nat.zero_le _ | assumption | exact OWD_le D)).mono
    le_rfl (Nat.size_le_size hVT)).liftL (x := xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0) (by xtac)
  have c3 := hm0.liftSB (t := topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j)) 1 1 c 0 0 0 0 0 0) (x := eS 0 1 D.capJ 0 0 0 0 0) (a := sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (p := dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (by rtac') (by rtac') (by rtac') (by rtac')
  have c4 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 5) (bitE) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (D.M) (mcnt D.M (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 (scSel (prM (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 D.M) 0 (i) (j) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (fillN D v π i j) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (D.M) (mcnt D.M (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 (scSel (prM (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 D.M) 0 (i) (j) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by rw [show bitE.eval (nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (D.M) (mcnt D.M (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 (scSel (prM (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 D.M) 0 (i) (j) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) = fillN D v π i j from by unfold bitE; simp only [eadd_eval, emul_eval, emod_eval, ediv_eval, ev_eval, ec_eval, esub_eval, epos_eval, elt_eval, nb_TB, nb_AB, nb_SB, topR_2, topR_3, sS_0, sS_1, sS_2, sS_3, sS_4, uS_L, tS_15]; rw [mcnt_eq_OWD]; exact bit_val D v π hi hj]; nbsimp') (by decide)
  have c5 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (TB 4) (eadd (ev (TB 4)) (emul (ev (AB 5)) (ev (AB 2)))) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (fillN D v π i j) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (D.M) (mcnt D.M (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 (scSel (prM (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 D.M) 0 (i) (j) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j) + fillN D v π i j * 2 ^ (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (fillN D v π i j) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (D.M) (mcnt D.M (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 (scSel (prM (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 D.M) 0 (i) (j) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have c6 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 5) (ec 0) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j) + fillN D v π i j * 2 ^ (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (fillN D v π i j) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (D.M) (mcnt D.M (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 (scSel (prM (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 D.M) 0 (i) (j) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j) + fillN D v π i j * 2 ^ (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (D.M) (mcnt D.M (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 (scSel (prM (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 D.M) 0 (i) (j) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have hc0 := ((run_stClr1 (m := D.M) (nv := n) (pa := arr (D.M + 1) (D.pext π) D.M) (ow := OWD D) (lc := 0) (bad := 0) (dbl := 0) (i2 := 0)
    (c2 := 0) (r2 := 0) (s2 := 0) (b2 := 0) (nn := 0) (i1 := D.M) (c1 := mcnt D.M (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) (s1 := scSel (prM (arr (D.M + 1) (D.pext π) D.M) (D.M + 1) (OWD D) (n + 1) i j) 0 D.M) (u := i) (w := j)
    (by simp only [List.mem_cons, List.mem_nil_iff, or_false]; rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> first | exact Nat.zero_le _ | assumption | exact OWD_le D | exact hmcT | exact hscT | exact hMT)).mono
    le_rfl (Nat.size_le_size hVT)).liftL (x := xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0) (by xtac)
  have c7 := hc0.liftSB (t := topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j) + fillN D v π i j * 2 ^ (i * n + j)) 1 1 c 0 0 0 0 0 0) (x := eS 0 1 D.capJ 0 0 0 0 0) (a := sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (p := dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (by rtac') (by rtac') (by rtac') (by rtac')
  have c8 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 1) (eadd (ev (AB 1)) (ec 1)) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j) + fillN D v π i j * 2 ^ (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j) + fillN D v π i j * 2 ^ (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j + 1) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have c9 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 4) (emul (ev (AB 4)) (ec 2)) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j) + fillN D v π i j * 2 ^ (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j + 1) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j) + fillN D v π i j * 2 ^ (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j + 1) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j * 2) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have c10 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 2) (emul (ev (AB 2)) (ec 2)) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j) + fillN D v π i j * 2 ^ (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j + 1) (2 ^ (i * n + j)) (2 ^ i) (2 ^ j * 2) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + j) + fillN D v π i j * 2 ^ (i * n + j)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (j + 1) (2 ^ (i * n + j) * 2) (2 ^ i) (2 ^ j * 2) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have hall := c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq (c9.seq c10))))))))
  refine (hall.congr_out ?_).mono (by omega) le_rfl
  have e1 := accq_succ D v π (i * n + j)
  rw [(div_mod_ij hj).1, (div_mod_ij hj).2] at e1
  rw [show i * n + (j + 1) = i * n + j + 1 by ring, e1, pow_succ 2 (i * n + j), pow_succ 2 j]

/-- One row: all columns, then the next row. -/
def outerB : LS NB :=
  .seq (.assign (AB 4) (ec 1)) (.seq (.rep (ev (TB 0)) innerB) (.seq (.assign (AB 1) (ec 0)) (.seq (.assign (AB 4) (ec 0))
    (.seq (.assign (AB 0) (eadd (ev (AB 0)) (ec 1))) (.assign (AB 3) (emul (ev (AB 3)) (ec 2)))))))

/-- **The output program**: all rows, then clearing; the run's success state. -/
def outL : LS NB :=
  .seq (.assign (AB 2) (ec 1)) (.seq (.assign (AB 3) (ec 1)) (.seq (.rep (ev (TB 0)) outerB) (.seq (.assign (AB 0) (ec 0))
    (.seq (.assign (AB 2) (ec 0)) (.seq (.assign (AB 3) (ec 0)) (.seq (.assign (SB (L 2)) (ec 0))
    (.seq (.assign (SB (X 21)) (ec 0)) (.assign (QB 1) (ec 0)))))))))

/-- The state before row `i`. -/
def foutS (i : ℕ) : Fin NB → ℕ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (0) (2 ^ (i * n)) (2 ^ i) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
theorem run_outerB {i : ℕ} (hi : i < n) :
    LS.Run outerB (foutS D v π d c i) (foutS D v π d c (i + 1)) (1000 + n * (1000 + D.M * (36 * D.M + 200) + 6)) (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hpaπ := hpa π
  have hVS := VS_le_VR D.M n
  have hS : ∀ {k : ℕ}, k ≤ n * n → 2 ^ k ≤ VR D.M n := fun hk =>
    ((Nat.pow_le_pow_right (by norm_num) hk).trans (le_VS le_rfl (by nlinarith [cube_ge n]))).trans hVS
  have hn1 : n ≤ VR D.M n := by omega
  have hd1 : d ≤ VR D.M n := by omega
  have hE1 : encE v.E ≤ VR D.M n := (encE_lt v.E).le.trans ((Nat.pow_le_pow_right (by norm_num) (by nlinarith)).trans (hS le_rfl))
  have hA1 : encA v.A ≤ VR D.M n := (encA_lt v.A).le.trans (hS le_rfl)
  have hc1 : c ≤ VR D.M n := by omega
  have hq : i * n + n ≤ n * n := by nlinarith
  have hacc0 : accq D v π (i * n) ≤ VR D.M n := (accq_lt D v π _).le.trans (hS (by nlinarith))
  have hacc : accq D v π (i * n + n) ≤ VR D.M n := (accq_lt D v π _).le.trans (hS hq)
  have hpq0 : 2 ^ (i * n) ≤ VR D.M n := hS (by nlinarith)
  have hpq : 2 ^ (i * n + n) ≤ VR D.M n := hS hq
  have hpi : 2 ^ i ≤ VR D.M n := hS (by nlinarith)
  have hpi2 : 2 ^ i * 2 ≤ VR D.M n := by rw [← pow_succ]; exact hS (by nlinarith)
  have hpn : 2 ^ n ≤ VR D.M n := hS (by nlinarith)
  have hi1 : i ≤ VR D.M n := by omega
  have hi2 : i + 1 ≤ VR D.M n := by omega
  unfold foutS
  have c1 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 4) (ec 1) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (0) (2 ^ (i * n)) (2 ^ i) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (0) (2 ^ (i * n)) (2 ^ i) (1) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have hrep := LS.Run.rep (n := ev (TB 0)) (s := innerB) (N := n) (S := 1000 + D.M * (36 * D.M + 200)) (W := Nat.size (VR D.M n))
    (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (0) (2 ^ (i * n)) (2 ^ i) (1) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (finS D v π d c i) (by unfold finS; simp) (by simp) (fun j hj => run_innerB D v π d c hdn hc hi hj)
    (by nbtac')
  have c2 : LS.Run (.rep (ev (TB 0)) innerB) (nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (0) (2 ^ (i * n)) (2 ^ i) (1) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (n) (2 ^ (i * n + n)) (2 ^ i) (2 ^ n) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) ((ev (TB 0) : RM.LE NB).steps + 2 + n * (1000 + D.M * (36 * D.M + 200) + 6))
      (Nat.size (VR D.M n)) := hrep.congr_out (by unfold finS; rfl)
  have c3 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 1) (ec 0) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (n) (2 ^ (i * n + n)) (2 ^ i) (2 ^ n) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (0) (2 ^ (i * n + n)) (2 ^ i) (2 ^ n) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have c4 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 4) (ec 0) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (0) (2 ^ (i * n + n)) (2 ^ i) (2 ^ n) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (0) (2 ^ (i * n + n)) (2 ^ i) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have c5 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 0) (eadd (ev (AB 0)) (ec 1)) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i) (0) (2 ^ (i * n + n)) (2 ^ i) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i + 1) (0) (2 ^ (i * n + n)) (2 ^ i) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have c6 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 3) (emul (ev (AB 3)) (ec 2)) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i + 1) (0) (2 ^ (i * n + n)) (2 ^ i) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (i * n + n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (i + 1) (0) (2 ^ (i * n + n)) (2 ^ i * 2) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have hall := c1.seq (c2.seq (c3.seq (c4.seq (c5.seq c6))))
  refine (hall.congr_out ?_).mono (by simp only [ev, RM.LE.steps]; omega) le_rfl
  rw [show (i + 1) * n = i * n + n by ring, pow_succ 2 i]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
/-- **The output program's run.** -/
theorem run_outL :
    LS.Run outL (nb (topR n d (encE v.E) (encA v.A) (0) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D (some π)))
      (nb (topR n d (encE v.E) (encA v.A) (encA (v.fill (D.graphOf π))) 1 1 c 0 0 0 0 0 0) (eS 0 0 D.capJ 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (stOut D none))
      (2000 + n * (1000 + n * (1000 + D.M * (36 * D.M + 200) + 6) + 6)) (Nat.size (VR D.M n)) := by
  obtain ⟨hm, hm4, how, hm2, hdl, hsq, hcap, hdV, hVU, hpa, hnn⟩ := run_facts D
  have hpaπ := hpa π
  have hVS := VS_le_VR D.M n
  have hS : ∀ {k : ℕ}, k ≤ n * n → 2 ^ k ≤ VR D.M n := fun hk =>
    ((Nat.pow_le_pow_right (by norm_num) hk).trans (le_VS le_rfl (by nlinarith [cube_ge n]))).trans hVS
  have hn1 : n ≤ VR D.M n := by omega
  have hd1 : d ≤ VR D.M n := by omega
  have hE1 : encE v.E ≤ VR D.M n := (encE_lt v.E).le.trans ((Nat.pow_le_pow_right (by norm_num) (by nlinarith)).trans (hS le_rfl))
  have hA1 : encA v.A ≤ VR D.M n := (encA_lt v.A).le.trans (hS le_rfl)
  have hc1 : c ≤ VR D.M n := by omega
  have hacc : accq D v π (n * n) ≤ VR D.M n := (accq_lt D v π _).le.trans (hS le_rfl)
  have hpq : 2 ^ (n * n) ≤ VR D.M n := hS le_rfl
  have hpn : 2 ^ n ≤ VR D.M n := hS (by nlinarith)
  rw [← accq_full]
  unfold stOut
  have c1 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 2) (ec 1) (σ := nb (topR n d (encE v.E) (encA v.A) (0) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (0) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (0) (0) (1) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have c2 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 3) (ec 1) (σ := nb (topR n d (encE v.E) (encA v.A) (0) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (0) (0) (1) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (0) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (0) (0) (1) (1) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have hrep := LS.Run.rep (n := ev (TB 0)) (s := outerB) (N := n) (S := 1000 + n * (1000 + D.M * (36 * D.M + 200) + 6)) (W := Nat.size (VR D.M n))
    (σ := nb (topR n d (encE v.E) (encA v.A) (0) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (0) (0) (1) (1) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (foutS D v π d c) (by unfold foutS; simp [accq]) (by simp)
    (fun i hi => run_outerB D v π d c hdn hc hi) (by nbtac')
  have c3 : LS.Run (.rep (ev (TB 0)) outerB) (nb (topR n d (encE v.E) (encA v.A) (0) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (0) (0) (1) (1) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0)))
      (nb (topR n d (encE v.E) (encA v.A) (accq D v π (n * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (n) (0) (2 ^ (n * n)) (2 ^ n) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0)))
      ((ev (TB 0) : RM.LE NB).steps + 2 + n * (1000 + n * (1000 + D.M * (36 * D.M + 200) + 6) + 6)) (Nat.size (VR D.M n)) := hrep.congr_out (by unfold foutS; rfl)
  have c4 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 0) (ec 0) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (n * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (n) (0) (2 ^ (n * n)) (2 ^ n) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (n * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (0) (0) (2 ^ (n * n)) (2 ^ n) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have c5 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 2) (ec 0) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (n * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (0) (0) (2 ^ (n * n)) (2 ^ n) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (n * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (0) (0) (0) (2 ^ n) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have c6 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (AB 3) (ec 0) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (n * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS (0) (0) (0) (2 ^ n) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (n * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have c7 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (SB (L 2)) (ec 0) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (n * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (n * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have c8 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (SB (X 21)) (ec 0) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (n * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (1) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (n * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  have c9 := LS.Run.assignTo (S := 100) (W := Nat.size (VR D.M n)) (QB 1) (ec 0) (σ := nb (topR n d (encE v.E) (encA v.A) (accq D v π (n * n)) 1 1 c 0 0 0 0 0 0) (eS 0 1 D.capJ 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbtac')
    (σ' := nb (topR n d (encE v.E) (encA v.A) (accq D v π (n * n)) 1 1 c 0 0 0 0 0 0) (eS 0 0 D.capJ 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (uS (tS (D.M) (D.M + 1) (0) (OWD D) (n + 1) (n) 0 0 0 0 0 0 0 0 (0) (0) 0 (0) 0 (0) (0) 0 0 0 0 0) (xS (0) (D.M ^ 4) (0) (0) (0) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (0) 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0))) (by nbsimp') (by decide)
  exact (c1.seq (c2.seq (c3.seq (c4.seq (c5.seq (c6.seq (c7.seq (c8.seq c9)))))))).mono (by simp only [ev, RM.LE.steps]; omega) le_rfl

end Out

end

end FullParams

end RegularSampling
