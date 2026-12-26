/-
  Certified numerics on the machine: the proposal's point mass `q(S)` as a fraction of integers (layout `HS 96 24`).

  With the candidate positions `c_i` (array `3`, count `24`), their vertices (array `5`), the integer weights `a_p`
  (array `6`) and the set code `S` (`26`):
  * the size `k = Σ_i [v(c_i) ∈ S]` (`25`) and the product `P = ∏_{v(c_i) ∈ S} a_{c_i}` (`50`);
  * the elementary symmetric polynomial `E = e_k(a_{c_0}, …)` (`51`) as a base-`B` digit of `∏_i (B + a_{c_i})`,
    `B = 1 + ∏_i (1 + a_{c_i})` (Vieta's formula, `esymm_digit`);
  * `C = binom(cnt, k)` (`52`) and `q = (19 P C + E)/(20 E C)` (`53`, `54`).
-/
import RegularSampling.Machine.RM.FpOKB
import Mathlib.RingTheory.Polynomial.Vieta

namespace RegularSampling

namespace RM

namespace HL

open Num Finset

/-! ### Base-`B` digits and Vieta's formula -/

theorem digit_sum (B : ℕ) (hB : 0 < B) : ∀ (N c : ℕ) (d : ℕ → ℕ), (∀ i < N, d i < B) → c < N →
    (∑ i ∈ range N, d i * B ^ i) / B ^ c % B = d c
  | 0, c, d, _, hc => absurd hc (Nat.not_lt_zero _)
  | N + 1, 0, d, hd, _ => by
    have e : ∑ i ∈ range N, d (i + 1) * B ^ (i + 1) = B * ∑ i ∈ range N, d (i + 1) * B ^ i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [sum_range_succ', pow_zero, Nat.div_one, mul_one, e, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (hd 0 (by omega))]
  | N + 1, c + 1, d, hd, hc => by
    have e : ∑ i ∈ range N, d (i + 1) * B ^ (i + 1) = B * ∑ i ∈ range N, d (i + 1) * B ^ i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [sum_range_succ', pow_zero, mul_one, e, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hB,
      Nat.div_eq_of_lt (hd 0 (by omega)), add_zero]
    exact digit_sum B hB N c (fun i => d (i + 1)) (fun i hi => hd (i + 1) (by omega)) (by omega)

/-- Vieta's formula at `X = B`. -/
theorem vieta_nat (s : Multiset ℕ) (B : ℕ) :
    (s.map fun r => B + r).prod = ∑ j ∈ range (Multiset.card s + 1), s.esymm j * B ^ (Multiset.card s - j) := by
  have h := congrArg (Polynomial.eval B) (Multiset.prod_X_add_C_eq_sum_esymm s)
  rw [Polynomial.eval_multiset_prod, Multiset.map_map] at h
  simpa [Function.comp_def, Polynomial.eval_finsetSum] using h

theorem esymm_le_prod (s : Multiset ℕ) {j : ℕ} (hj : j ≤ Multiset.card s) :
    s.esymm j ≤ (s.map fun r => 1 + r).prod := by
  rw [vieta_nat]
  have := single_le_sum (f := fun j => s.esymm j * 1 ^ (Multiset.card s - j)) (fun _ _ => Nat.zero_le _)
    (mem_range.2 (Nat.lt_succ_of_le hj))
  simpa using this

/-- **`e_k` as a digit**: `e_k(s) = ⌊∏ (B + r) / B^{|s| − k}⌋ mod B` once `B > ∏ (1 + r)`. -/
theorem esymm_digit (s : Multiset ℕ) {k : ℕ} (hk : k ≤ Multiset.card s) {B : ℕ}
    (hB : (s.map fun r => 1 + r).prod < B) :
    (s.map fun r => B + r).prod / B ^ (Multiset.card s - k) % B = s.esymm k := by
  set N := Multiset.card s
  have hB0 : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hB
  rw [vieta_nat, ← sum_range_reflect]
  have e : ∑ j ∈ range (N + 1), s.esymm (N + 1 - 1 - j) * B ^ (N - (N + 1 - 1 - j)) =
      ∑ j ∈ range (N + 1), s.esymm (N - j) * B ^ j :=
    sum_congr rfl fun j hj => by
      have := mem_range.1 hj
      rw [show N + 1 - 1 - j = N - j by omega, show N - (N - j) = j by omega]
  rw [e, digit_sum B hB0 (N + 1) (N - k) (fun j => s.esymm (N - j))
    (fun i hi => lt_of_le_of_lt (esymm_le_prod s (by omega)) hB) (by omega), show N - (N - k) = k by omega]

/-! ### Products over the candidate list -/

theorem sum_range_getD {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∀ l : List ℕ, ∑ j ∈ range l.length, g (l.getD j 0) = (l.map g).sum
  | [] => by simp
  | a :: t => by
    rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← sum_range_getD g t]
    simp [add_comm]

theorem prod_range_getD {M : Type*} [CommMonoid M] (g : ℕ → M) :
    ∀ l : List ℕ, ∏ j ∈ range l.length, g (l.getD j 0) = (l.map g).prod
  | [] => by simp
  | a :: t => by
    rw [List.length_cons, prod_range_succ', List.map_cons, List.prod_cons, ← prod_range_getD g t]
    simp [mul_comm]

theorem getD_mem {l : List ℕ} {j : ℕ} (hj : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj

/-! ### The values -/

section Vals

variable (cl : List ℕ) (rv wt : ℕ → ℕ) (S : ℕ)

/-- Is the vertex of position `c` in `S`? -/
def qBit (c : ℕ) : ℕ := S / 2 ^ rv c % 2
/-- `k`. -/
def qKv : ℕ := (cl.map (qBit rv S)).sum
/-- `P`. -/
def qPv : ℕ := (cl.map fun c => if qBit rv S c ≠ 0 then wt c else 1).prod
/-- The base `B`. -/
def qBv : ℕ := 1 + (cl.map fun c => 1 + wt c).prod
/-- `E`. -/
def qEv : ℕ := (cl.map fun c => qBv cl wt + wt c).prod / qBv cl wt ^ (cl.length - qKv cl rv S) % qBv cl wt
/-- `C`. -/
def qCv : ℕ := cl.length.factorial / ((qKv cl rv S).factorial * (cl.length - qKv cl rv S).factorial)
/-- The numerator and denominator of `q`. -/
def qNv : ℕ := 19 * qPv cl rv wt S * qCv cl rv S + qEv cl rv wt S
def qDv : ℕ := 20 * qEv cl rv wt S * qCv cl rv S

theorem qEv_eq (hk : qKv cl rv S ≤ cl.length) :
    qEv cl rv wt S = ((cl.map wt : List ℕ) : Multiset ℕ).esymm (qKv cl rv S) := by
  have h := esymm_digit ((cl.map wt : List ℕ) : Multiset ℕ) (k := qKv cl rv S) (B := qBv cl wt)
    (by simpa using hk) (by simp [qBv, List.map_map, Function.comp_def])
  simpa [qEv, List.map_map, Function.comp_def] using h

theorem qCv_eq (hk : qKv cl rv S ≤ cl.length) : qCv cl rv S = cl.length.choose (qKv cl rv S) :=
  (Nat.choose_eq_factorial_div_factorial hk).symm

end Vals

/-! ### The expressions -/

/-- The weight of the `j`-th candidate (`j` the innermost local). -/
def wIE : E := qg 6 (qg 3 (qL 0))
/-- Is the `j`-th candidate's vertex in `S`? -/
def bIE : E := qo (qdv (qv 26) (qP (qg 5 (qg 3 (qL 0))) (qc 2))) (qc 2)
/-- `k`. -/
def kQE : E := qS (qv 24) bIE
/-- `P`. -/
def pQE : E := qP (qv 24) (qI bIE wIE (qc 1))
/-- The base `B`. -/
def bQE : E := qa (qc 1) (qP (qv 24) (qa (qc 1) wIE))
/-- `E`, with `B` bound. -/
def eQE : E := qT bQE (qo (qdv (qP (qv 24) (qa (qL 1) wIE)) (qP (qs (qv 24) (qv 25)) (qL 1))) (qL 0))
/-- `n!`. -/
def fcE (n : E) : E := qP n (qa (qL 0) (qc 1))
/-- `C`. -/
def cQE : E := qdv (fcE (qv 24)) (qm (fcE (qv 25)) (fcE (qs (qv 24) (qv 25))))
/-- The numerator and the denominator. -/
def nQE : E := qa (qm (qm (qc 19) (qv 50)) (qv 52)) (qv 51)
def dQE : E := qm (qm (qc 20) (qv 51)) (qv 52)

theorem q_chk : kQE.gv 76 = true ∧ kQE.lc 0 = true ∧ 76 + kQE.dep ≤ 96 ∧ kQE.ni = true ∧
    pQE.gv 76 = true ∧ pQE.lc 0 = true ∧ 76 + pQE.dep ≤ 96 ∧ pQE.ni = true ∧
    eQE.gv 76 = true ∧ eQE.lc 0 = true ∧ 76 + eQE.dep ≤ 96 ∧ eQE.ni = true ∧
    cQE.gv 76 = true ∧ cQE.lc 0 = true ∧ 76 + cQE.dep ≤ 96 ∧ cQE.ni = true ∧
    nQE.gv 76 = true ∧ nQE.lc 0 = true ∧ 76 + nQE.dep ≤ 96 ∧ nQE.ni = true ∧
    dQE.gv 76 = true ∧ dQE.lc 0 = true ∧ 76 + dQE.dep ≤ 96 ∧ dQE.ni = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl,
    ?_, rfl⟩ <;>
  simp [kQE, pQE, eQE, cQE, nQE, dQE, bIE, wIE, bQE, fcE, qc, qP, qS, qv, qm, qa, qs, qo, qdv, qg, qL, qI, qT,
    Ex.dep]

/-! ### The context and the values -/

/-- The inputs of the `q` block. -/
structure QCtx (cl : List ℕ) (rv wt : ℕ → ℕ) (S : ℕ) (σ : St 96 24) : Prop where
  h24 : σ.s 24 = cl.length
  h26 : σ.s 26 = S
  hA3 : ∀ j < cl.length, σ.A 3 j = cl.getD j 0
  hA5 : ∀ c ∈ cl, σ.A 5 c = rv c
  hA6 : ∀ c ∈ cl, σ.A 6 c = wt c

/-- The size hypotheses of the `q` block. -/
structure QB (cl : List ℕ) (rv wt : ℕ → ℕ) (S K μ L : ℕ) : Prop where
  hμ1 : 1 ≤ μ
  hKμ : K ≤ 2 ^ μ
  hlK : cl.length ≤ K
  hlL : cl.length ≤ L
  hcL : ∀ c ∈ cl, c < L
  hcμ : ∀ c ∈ cl, c ≤ 2 ^ μ
  hrK : ∀ c ∈ cl, rv c ≤ K
  hwμ : ∀ c ∈ cl, wt c ≤ 2 ^ μ
  hSμ : S ≤ 2 ^ μ
  h20 : 20 ≤ 2 ^ μ
  hk : qKv cl rv S ≤ cl.length
  hPμ : qPv cl rv wt S ≤ 2 ^ μ
  hEμ : qEv cl rv wt S ≤ 2 ^ μ
  hCμ : qCv cl rv S ≤ 2 ^ μ

/-- The bounds on `O` for the `q` block. -/
structure QO (K μ O : ℕ) : Prop where
  hk : (2 : ℤ) ^ (μ * kQE.WA K) < O
  hp : (2 : ℤ) ^ (μ * pQE.WA K) < O
  he : (2 : ℤ) ^ (μ * eQE.WA K) < O
  hc : (2 : ℤ) ^ (μ * cQE.WA K) < O
  hn : (2 : ℤ) ^ (μ * nQE.WA K) < O
  hd : (2 : ℤ) ^ (μ * dQE.WA K) < O

theorem fcE_ev {σ : St 96 24} (e : E) (ρ : List ℤ) (n : ℕ) (hn : e.ev ρ σ = n) : (fcE e).ev ρ σ = (n.factorial : ℕ) := by
  simp only [fcE, ev_qP, ev_qa, ev_qL, ev_qc, List.getD_cons_zero, hn, Int.toNat_natCast]
  rw [← prod_range_add_one_eq_factorial]; push_cast; rfl

section Ev

variable {cl : List ℕ} {rv wt : ℕ → ℕ} {S : ℕ} {σ : St 96 24} (C : QCtx cl rv wt S σ)
include C

theorem wIE_ev {j : ℕ} (hj : j < cl.length) (ρ : List ℤ) : wIE.ev ((j : ℤ) :: ρ) σ = wt (cl.getD j 0) := by
  simp only [wIE, ev_qg, ev_qL, List.getD_cons_zero, Int.toNat_natCast, C.hA3 j hj, C.hA6 _ (getD_mem hj)]

theorem bIE_ev {j : ℕ} (hj : j < cl.length) (ρ : List ℤ) :
    bIE.ev ((j : ℤ) :: ρ) σ = qBit rv S (cl.getD j 0) := by
  simp only [bIE, ev_qo, ev_qdv, ev_qP, ev_qg, ev_qL, ev_qv, ev_qc, List.getD_cons_zero, Int.toNat_natCast,
    C.hA3 j hj, C.hA5 _ (getD_mem hj), C.h26, prod_const, card_range, qBit]
  push_cast; rfl

theorem kQE_ev : kQE.ev [] σ = qKv cl rv S := by
  simp only [kQE, ev_qS, ev_qv, C.h24, Int.toNat_natCast]
  rw [sum_congr rfl fun j hj => bIE_ev C (mem_range.1 hj) [], qKv, ← sum_range_getD]
  push_cast; rfl

theorem pQE_ev : pQE.ev [] σ = qPv cl rv wt S := by
  simp only [pQE, ev_qP, ev_qI, ev_qv, ev_qc, C.h24, Int.toNat_natCast]
  rw [prod_congr rfl fun j hj => by rw [bIE_ev C (mem_range.1 hj), wIE_ev C (mem_range.1 hj)], qPv,
    ← prod_range_getD]
  push_cast; simp only [ne_eq, Nat.cast_eq_zero]

theorem bQE_ev : bQE.ev [] σ = qBv cl wt := by
  simp only [bQE, ev_qa, ev_qP, ev_qv, ev_qc, C.h24, Int.toNat_natCast]
  rw [prod_congr rfl fun j hj => by rw [wIE_ev C (mem_range.1 hj)], qBv, ← prod_range_getD]
  push_cast; rfl

theorem eQE_ev (h25 : σ.s 25 = qKv cl rv S) (hk : qKv cl rv S ≤ cl.length) : eQE.ev [] σ = qEv cl rv wt S := by
  simp only [eQE, ev_qT, ev_qo, ev_qdv, ev_qP, ev_qa, ev_qs, ev_qL, ev_qv, C.h24, h25, Int.toNat_natCast,
    List.getD_cons_zero, List.getD_cons_succ, bQE_ev C, prod_const, card_range]
  rw [prod_congr rfl fun j hj => by rw [wIE_ev C (mem_range.1 hj)], qEv, ← prod_range_getD,
    show ((cl.length : ℤ) - (qKv cl rv S : ℤ)).toNat = cl.length - qKv cl rv S by omega]
  push_cast; rfl

theorem cQE_ev (h25 : σ.s 25 = qKv cl rv S) (hk : qKv cl rv S ≤ cl.length) : cQE.ev [] σ = qCv cl rv S := by
  simp only [cQE, ev_qdv, ev_qm]
  rw [fcE_ev _ _ cl.length (by simp [C.h24]), fcE_ev _ _ (qKv cl rv S) (by simp [h25]),
    fcE_ev _ _ (cl.length - qKv cl rv S) (by simp [C.h24, h25]; omega), qCv]
  push_cast; rfl

end Ev

/-! ### The side conditions -/

section Sd

variable {cl : List ℕ} {rv wt : ℕ → ℕ} {S K μ L : ℕ} {σ : St 96 24} (C : QCtx cl rv wt S σ)
  (B : QB cl rv wt S K μ L)
include C B

theorem q_small : |(1 : ℤ)| ≤ 2 ^ μ ∧ |(2 : ℤ)| ≤ 2 ^ μ ∧ |(19 : ℤ)| ≤ 2 ^ μ ∧ |(20 : ℤ)| ≤ 2 ^ μ := by
  have h := B.h20
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_of_pos (by norm_num)] <;> exact_mod_cast (show _ ≤ 2 ^ μ by omega)

theorem wIE_sd {j : ℕ} (hj : j < cl.length) (ρ : List ℤ) : wIE.Sd L K μ ((j : ℤ) :: ρ) σ := by
  have hm := getD_mem hj
  simp only [wIE, Sd_qg, Sd_qL, ev_qg, ev_qL, List.getD_cons_zero, Int.toNat_natCast, C.hA3 j hj, C.hA6 _ hm]
  refine ⟨⟨trivial, by positivity, ?_, leaf_nat (B.hcμ _ hm)⟩, by positivity, ?_, leaf_nat (B.hwμ _ hm)⟩
  · exact_mod_cast lt_of_lt_of_le hj B.hlL
  · exact_mod_cast B.hcL _ hm

theorem bIE_sd {j : ℕ} (hj : j < cl.length) (ρ : List ℤ) : bIE.Sd L K μ ((j : ℤ) :: ρ) σ := by
  have hm := getD_mem hj
  obtain ⟨-, l2, -, -⟩ := q_small C B
  simp only [bIE, Sd_qo, Sd_qdv, Sd_qP, Sd_qg, Sd_qL, Sd_qv, Sd_qc, ev_qP, ev_qg, ev_qL, ev_qc,
    List.getD_cons_zero, Int.toNat_natCast, C.hA3 j hj, C.hA5 _ hm, C.h26, prod_const, card_range]
  refine ⟨⟨leaf_nat B.hSμ, ⟨⟨⟨trivial, by positivity, ?_, leaf_nat (B.hcμ _ hm)⟩, by positivity, ?_,
    leaf_nat (le_trans (B.hrK _ hm) B.hKμ)⟩, B.hrK _ hm, fun _ _ => l2⟩, by positivity⟩, l2, by norm_num⟩
  · exact_mod_cast lt_of_lt_of_le hj B.hlL
  · exact_mod_cast B.hcL _ hm

theorem kQE_sd : kQE.Sd L K μ [] σ := by
  simp only [kQE, Sd_qS, Sd_qv, ev_qv, C.h24, Int.toNat_natCast]
  exact ⟨leaf_nat (le_trans B.hlK B.hKμ), B.hlK, fun j hj => bIE_sd C B hj []⟩

theorem pQE_sd : pQE.Sd L K μ [] σ := by
  obtain ⟨l1, -, -, -⟩ := q_small C B
  simp only [pQE, Sd_qP, Sd_qI, Sd_qv, Sd_qc, ev_qv, C.h24, Int.toNat_natCast]
  exact ⟨leaf_nat (le_trans B.hlK B.hKμ), B.hlK, fun j hj => ⟨bIE_sd C B hj [], fun _ => wIE_sd C B hj [],
    fun _ => l1⟩⟩

theorem bQE_sd : bQE.Sd L K μ [] σ := by
  obtain ⟨l1, -, -, -⟩ := q_small C B
  simp only [bQE, Sd_qa, Sd_qP, Sd_qv, Sd_qc, ev_qv, C.h24, Int.toNat_natCast]
  exact ⟨l1, leaf_nat (le_trans B.hlK B.hKμ), B.hlK, fun j hj => ⟨l1, wIE_sd C B hj []⟩⟩

theorem eQE_sd (h25 : σ.s 25 = qKv cl rv S) : eQE.Sd L K μ [] σ := by
  have hB : (0 : ℤ) < qBv cl wt := by unfold qBv; positivity
  simp only [eQE, Sd_qT, Sd_qo, Sd_qdv, Sd_qP, Sd_qa, Sd_qs, Sd_qL, Sd_qv, ev_qP, ev_qs, ev_qv, ev_qL, C.h24, h25,
    Int.toNat_natCast, List.getD_cons_zero, List.getD_cons_succ, bQE_ev C, prod_const, card_range]
  have hk := B.hk
  have hlK := B.hlK
  refine ⟨bQE_sd C B, ⟨⟨leaf_nat (le_trans B.hlK B.hKμ), B.hlK, fun j hj => ⟨trivial, wIE_sd C B hj _⟩⟩,
    ⟨⟨leaf_nat (le_trans B.hlK B.hKμ), leaf_nat (le_trans hk (le_trans B.hlK B.hKμ))⟩, by omega,
      fun _ _ => trivial⟩, by positivity⟩, trivial, hB⟩

theorem cQE_sd (h25 : σ.s 25 = qKv cl rv S) : cQE.Sd L K μ [] σ := by
  obtain ⟨l1, -, -, -⟩ := q_small C B
  have hk := B.hk
  have hlK := B.hlK
  have e1 := fcE_ev (σ := σ) (qv 25) [] (qKv cl rv S) (by simp [h25])
  have e2 := fcE_ev (σ := σ) (qs (qv 24) (qv 25)) [] (cl.length - qKv cl rv S) (by simp [C.h24, h25]; omega)
  simp only [cQE, Sd_qdv, Sd_qm, ev_qm, e1, e2]
  simp only [fcE, Sd_qP, Sd_qa, Sd_qL, Sd_qc, Sd_qs, Sd_qv, ev_qv, ev_qs, C.h24, h25, Int.toNat_natCast]
  have a24 := leaf_nat (le_trans B.hlK B.hKμ)
  have a25 := leaf_nat (le_trans hk (le_trans B.hlK B.hKμ))
  refine ⟨⟨a24, B.hlK, fun _ _ => ⟨trivial, l1⟩⟩, ⟨⟨a25, le_trans hk B.hlK, fun _ _ => ⟨trivial, l1⟩⟩,
    ⟨⟨a24, a25⟩, by omega, fun _ _ => ⟨trivial, l1⟩⟩⟩, by positivity⟩

theorem nQE_sd (h50 : σ.s 50 = qPv cl rv wt S) (h51 : σ.s 51 = qEv cl rv wt S) (h52 : σ.s 52 = qCv cl rv S) :
    nQE.Sd L K μ [] σ := by
  obtain ⟨-, -, l19, -⟩ := q_small C B
  simp only [nQE, Sd_qa, Sd_qm, Sd_qc, Sd_qv, h50, h51, h52]
  exact ⟨⟨⟨l19, leaf_nat B.hPμ⟩, leaf_nat B.hCμ⟩, leaf_nat B.hEμ⟩

theorem dQE_sd (h51 : σ.s 51 = qEv cl rv wt S) (h52 : σ.s 52 = qCv cl rv S) : dQE.Sd L K μ [] σ := by
  obtain ⟨-, -, -, l20⟩ := q_small C B
  simp only [dQE, Sd_qm, Sd_qc, Sd_qv, h51, h52]
  exact ⟨⟨l20, leaf_nat B.hEμ⟩, leaf_nat B.hCμ⟩

end Sd

/-! ### The block -/

/-- **The `q` block.** -/
def qProg : HS 96 24 :=
  .seq (asgP 25 76 kQE) (.seq (asgP 50 76 pQE) (.seq (asgP 51 76 eQE) (.seq (asgP 52 76 cQE)
    (.seq (asgP 53 76 nQE) (asgP 54 76 dQE)))))

/-- The operation count of the `q` block. -/
def qblS (K L : ℕ) : ℕ :=
  (kQE.cb K L + 80) + ((pQE.cb K L + 80) + ((eQE.cb K L + 80) + ((cQE.cb K L + 80) + ((nQE.cb K L + 80) +
    (dQE.cb K L + 80)))))

/-- **The `q` block** writes the numerator (`53`) and the denominator (`54`) of `q`. -/
theorem qProg_HT {O : ℕ} (hO1 : 1 ≤ O) {cl : List ℕ} {rv wt : ℕ → ℕ} {S K μ L : ℕ} (B : QB cl rv wt S K μ L)
    (HO : QO K μ O) {R : St 96 24 → Prop} (hR : VStable {25, 50, 51, 52, 53, 54} R)
    (hRv : ∀ σ, R σ → QCtx cl rv wt S σ) :
    HT O L R qProg (fun σ => R σ ∧ σ.s 53 = (qNv cl rv wt S : ℤ) ∧ σ.s 54 = (qDv cl rv wt S : ℤ)) (qblS K L) := by
  obtain ⟨kg, kl, kd, kn, pg, pl, pd, pn, eg, el, ed, en, cg, cl', cd, cn, ng, nl, nd, nn, dg, dl, dd, dn⟩ := q_chk
  have ok : ∀ {e : E} {σ : St 96 24}, e.ni = true → e.Sd L K μ [] σ → (2 : ℤ) ^ (μ * e.WA K) < O →
      e.Ok O L K [] σ := fun hni hsd hO => Ex.ok_of_sdW hni B.hμ1 (Ex.envB0 μ) B.hKμ hsd (Ex.envZ0 μ) hO
  have a1 : HT O L R (asgP 25 76 kQE) (fun τ => R τ ∧ τ.s 25 = (qKv cl rv S : ℤ)) (kQE.cb K L + 80) :=
    asg_HT hO1 76 K 76 25 kQE R R _ kg kl le_rfl kd
      (fun σ h => ⟨ok kn (kQE_sd (hRv σ h) B) HO.hk, kQE_ev (hRv σ h), h⟩) (hR.asg 25 (by simp))
  have a2 : HT O L (fun τ => R τ ∧ τ.s 25 = (qKv cl rv S : ℤ)) (asgP 50 76 pQE)
      (fun τ => (R τ ∧ τ.s 25 = (qKv cl rv S : ℤ)) ∧ τ.s 50 = (qPv cl rv wt S : ℤ)) (pQE.cb K L + 80) :=
    asg_HT hO1 76 K 76 50 pQE _ _ _ pg pl le_rfl pd
      (fun σ h => ⟨ok pn (pQE_sd (hRv σ h.1) B) HO.hp, pQE_ev (hRv σ h.1), h⟩)
      (fun σ τ h hs hA => ⟨hR.asg 50 (by simp) σ τ h.1 hs hA, (hs 25 (by decide) (by decide)).trans h.2⟩)
  have a3 : HT O L (fun τ => (R τ ∧ τ.s 25 = (qKv cl rv S : ℤ)) ∧ τ.s 50 = (qPv cl rv wt S : ℤ)) (asgP 51 76 eQE)
      (fun τ => ((R τ ∧ τ.s 25 = (qKv cl rv S : ℤ)) ∧ τ.s 50 = (qPv cl rv wt S : ℤ)) ∧
        τ.s 51 = (qEv cl rv wt S : ℤ)) (eQE.cb K L + 80) :=
    asg_HT hO1 76 K 76 51 eQE _ _ _ eg el le_rfl ed
      (fun σ h => ⟨ok en (eQE_sd (hRv σ h.1.1) B h.1.2) HO.he, eQE_ev (hRv σ h.1.1) h.1.2 B.hk, h⟩)
      (fun σ τ h hs hA => ⟨⟨hR.asg 51 (by simp) σ τ h.1.1 hs hA, (hs 25 (by decide) (by decide)).trans h.1.2⟩,
        (hs 50 (by decide) (by decide)).trans h.2⟩)
  have a4 : HT O L (fun τ => ((R τ ∧ τ.s 25 = (qKv cl rv S : ℤ)) ∧ τ.s 50 = (qPv cl rv wt S : ℤ)) ∧
        τ.s 51 = (qEv cl rv wt S : ℤ)) (asgP 52 76 cQE)
      (fun τ => (((R τ ∧ τ.s 25 = (qKv cl rv S : ℤ)) ∧ τ.s 50 = (qPv cl rv wt S : ℤ)) ∧
        τ.s 51 = (qEv cl rv wt S : ℤ)) ∧ τ.s 52 = (qCv cl rv S : ℤ)) (cQE.cb K L + 80) :=
    asg_HT hO1 76 K 76 52 cQE _ _ _ cg cl' le_rfl cd
      (fun σ h => ⟨ok cn (cQE_sd (hRv σ h.1.1.1) B h.1.1.2) HO.hc, cQE_ev (hRv σ h.1.1.1) h.1.1.2 B.hk, h⟩)
      (fun σ τ h hs hA => ⟨⟨⟨hR.asg 52 (by simp) σ τ h.1.1.1 hs hA,
        (hs 25 (by decide) (by decide)).trans h.1.1.2⟩, (hs 50 (by decide) (by decide)).trans h.1.2⟩,
        (hs 51 (by decide) (by decide)).trans h.2⟩)
  have a5 : HT O L (fun τ => (((R τ ∧ τ.s 25 = (qKv cl rv S : ℤ)) ∧ τ.s 50 = (qPv cl rv wt S : ℤ)) ∧
        τ.s 51 = (qEv cl rv wt S : ℤ)) ∧ τ.s 52 = (qCv cl rv S : ℤ)) (asgP 53 76 nQE)
      (fun τ => (R τ ∧ τ.s 51 = (qEv cl rv wt S : ℤ) ∧ τ.s 52 = (qCv cl rv S : ℤ)) ∧
        τ.s 53 = (qNv cl rv wt S : ℤ)) (nQE.cb K L + 80) :=
    asg_HT hO1 76 K 76 53 nQE _ _ _ ng nl le_rfl nd
      (fun σ h => ⟨ok nn (nQE_sd (hRv σ h.1.1.1.1) B h.1.1.2 h.1.2 h.2) HO.hn, by
        simp only [nQE, ev_qa, ev_qm, ev_qc, ev_qv, h.1.1.2, h.1.2, h.2, qNv]; push_cast; ring,
        h.1.1.1.1, h.1.2, h.2⟩)
      (fun σ τ h hs hA => ⟨hR.asg 53 (by simp) σ τ h.1 hs hA, (hs 51 (by decide) (by decide)).trans h.2.1,
        (hs 52 (by decide) (by decide)).trans h.2.2⟩)
  have a6 : HT O L (fun τ => (R τ ∧ τ.s 51 = (qEv cl rv wt S : ℤ) ∧ τ.s 52 = (qCv cl rv S : ℤ)) ∧
        τ.s 53 = (qNv cl rv wt S : ℤ)) (asgP 54 76 dQE)
      (fun τ => (R τ ∧ τ.s 53 = (qNv cl rv wt S : ℤ)) ∧ τ.s 54 = (qDv cl rv wt S : ℤ)) (dQE.cb K L + 80) :=
    asg_HT hO1 76 K 76 54 dQE _ _ _ dg dl le_rfl dd
      (fun σ h => ⟨ok dn (dQE_sd (hRv σ h.1.1) B h.1.2.1 h.1.2.2) HO.hd, by
        simp only [dQE, ev_qm, ev_qc, ev_qv, h.1.2.1, h.1.2.2, qDv]; push_cast; ring, h.1.1, h.2⟩)
      (fun σ τ h hs hA => ⟨hR.asg 54 (by simp) σ τ h.1 hs hA, (hs 53 (by decide) (by decide)).trans h.2⟩)
  exact (HT.seq hO1 a1 (HT.seq hO1 a2 (HT.seq hO1 a3 (HT.seq hO1 a4 (HT.seq hO1 a5 a6))))).post
    fun τ h => ⟨h.1.1, h.1.2, h.2⟩

end HL

end RM

end RegularSampling
