/-
  Certified numerics on the machine: the cumulants and the exponent of `F_p` (layout `HS 96 24`).

  From the moments `μ s` in array `13`, the table `19` of the cumulants `cumZ μ r` (`kapEnt`, by the cumulant
  recursion with binomials `n!/(k!(n−k)!)`), and the exponent's numerator `numE` (`numEE`) and denominator `denE`
  (`denEE`) with `denM = D^{ℓ₀/2} ℓ₀!`.
-/
import RegularSampling.Machine.RM.FpMomP

namespace RegularSampling

namespace RM

namespace HL

open Num Finset IM.CumAux

/-! ### Expressions -/

section Exprs

variable (ℓ₀ r₀ : ℕ)

/-- `n!` for the value `n` of `e`. -/
def factE (e : E) : E := qP e (qa (qL 0) (qc 1))

/-- `C(n, k) = n!/(k!(n − k)!)`. -/
def binE (n k : E) : E := qdv (factE n) (qm (factE k) (factE (qs n k)))

/-- **An entry of the cumulant table** at `r` (local `0`): `μ r − Σ_{s < r−1} C(r−1, s) κ(s+1) μ(r−1−s)`. -/
def kapEnt : E :=
  qI (qL 0)
    (qT (qs (qL 0) (qc 1))
      (qs (qg 13 (qL 1))
        (qS (qL 0) (qm (qm (binE (qL 1) (qL 0)) (qg 19 (qa (qL 0) (qc 1)))) (qg 13 (qs (qL 1) (qL 0)))))))
    (qc 0)

/-- `denM = D^{ℓ₀/2} ℓ₀!`. -/
def denME : E := qm (qP (qc ((ℓ₀ / 2 : ℕ) : ℤ)) (qv 43)) (factE (qc ℓ₀))

/-- **The exponent's numerator** `Σ_{i < r₀} κ(i+1) denM^{r₀−1−i} r₀^{(r₀−1−i)}` (falling). -/
def numEE : E :=
  qT (denME ℓ₀)
    (qS (qc r₀) (qm (qm (qg 19 (qa (qL 0) (qc 1))) (qP (qs (qs (qc r₀) (qL 0)) (qc 1)) (qL 2)))
      (qP (qs (qs (qc r₀) (qL 0)) (qc 1)) (qs (qc r₀) (qL 0)))))

/-- **The exponent's denominator** `denM^{r₀} r₀!`. -/
def denEE : E := qT (denME ℓ₀) (qm (qP (qc r₀) (qL 1)) (factE (qc r₀)))

end Exprs

/-! ### Values -/

section Values

variable {ℓ₀ r₀ : ℕ} {ρ : List ℤ} {σ : St 96 24}

theorem ev_factE {e : E} {n : ℕ} (he : e.ev ρ σ = n) : (factE e).ev ρ σ = (n.factorial : ℤ) := by
  simp only [factE, ev_qP, ev_qa, ev_qL, ev_qc, List.getD_cons_zero, he, Int.toNat_natCast]
  rw [← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl

theorem ev_binE {n k : E} {N Kk : ℕ} (hn : n.ev ρ σ = N) (hk : k.ev ρ σ = Kk) (hKN : Kk ≤ N) :
    (binE n k).ev ρ σ = (N.choose Kk : ℤ) := by
  have hs : (qs n k).ev ρ σ = ((N - Kk : ℕ) : ℤ) := by simp only [ev_qs, hn, hk]; push_cast [Nat.cast_sub hKN]; ring
  simp only [binE, ev_qdv, ev_qm, ev_factE hn, ev_factE hk, ev_factE hs]
  have h := Nat.choose_mul_factorial_mul_factorial hKN
  have hpos : (0 : ℤ) < (Kk.factorial : ℤ) * ((N - Kk).factorial : ℤ) := by positivity
  rw [← h]; push_cast
  rw [mul_assoc, Int.mul_ediv_cancel _ hpos.ne']

theorem ev_denME (hD : σ.s 43 = D) : (denME ℓ₀).ev ρ σ = denM D ℓ₀ := by
  simp only [denME, ev_qm, ev_qP, ev_qc, ev_qv, hD, Int.toNat_natCast, prod_const, card_range, denM]
  rw [ev_factE (n := ℓ₀) (by simp)]

/-- **An entry of the cumulant table** is `cumZ μ r`. -/
theorem ev_kapEnt (μ : ℕ → ℤ) {r : ℕ} (hMU : ∀ s ≤ r, σ.A 13 s = μ s)
    (hprev : ∀ i < r, σ.A 19 i = cumZ μ i) : (kapEnt).ev [(r : ℤ)] σ = cumZ μ r := by
  rcases r with _ | r
  · simp [kapEnt, cumZ]
  simp only [kapEnt, ev_qI, ev_qL, List.getD_cons_zero]
  rw [if_pos (by positivity), ev_qT]
  have hr' : (qs (qL 0) (qc 1)).ev [((r + 1 : ℕ) : ℤ)] σ = (r : ℤ) := by
    simp only [ev_qs, ev_qL, ev_qc, List.getD_cons_zero]; push_cast; ring
  rw [hr', cumZ]
  simp only [ev_qs, ev_qg, ev_qL, List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast, ev_qS, ev_qm,
    ev_qa, ev_qc]
  rw [hMU _ le_rfl, ← Fin.sum_univ_eq_sum_range (fun s => (binE (qL 1) (qL 0)).ev [(s : ℤ), (r : ℤ), ((r + 1 : ℕ) : ℤ)] σ *
    σ.A 19 ((s : ℤ) + 1).toNat * σ.A 13 ((r : ℤ) - s).toNat)]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  have hs := s.2
  rw [ev_binE (N := r) (Kk := s) rfl rfl hs.le, show ((s : ℕ) : ℤ) + 1 = (((s : ℕ) + 1 : ℕ) : ℤ) by push_cast; ring,
    Int.toNat_natCast, hprev _ (by omega), show (r : ℤ) - (s : ℕ) = ((r - s : ℕ) : ℤ) by
      rw [Nat.cast_sub hs.le], Int.toNat_natCast, hMU _ (by omega)]

/-- **The exponent's numerator.** -/
theorem ev_numEE (μ : ℕ → ℤ) (hD : σ.s 43 = D) (hK : ∀ i < r₀ + 1, σ.A 19 i = cumZ μ i) :
    (numEE ℓ₀ r₀).ev [] σ = ∑ r ∈ Icc 1 r₀, cumZ μ r * denM D ℓ₀ ^ (r₀ - r) * (r₀.descFactorial (r₀ - r) : ℤ) := by
  simp only [numEE, ev_qT, ev_denME hD, ev_qS, ev_qc, Int.toNat_natCast]
  rw [show Icc 1 r₀ = Ico 1 (r₀ + 1) from rfl, sum_Ico_eq_sum_range, show r₀ + 1 - 1 = r₀ by omega]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  simp only [ev_qm, ev_qg, ev_qa, ev_qL, ev_qc, ev_qP, ev_qs, List.getD_cons_zero, List.getD_cons_succ]
  rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast, hK _ (by omega),
    show ((r₀ : ℤ) - i - 1) = ((r₀ - (1 + i) : ℕ) : ℤ) by rw [Nat.cast_sub (by omega)]; push_cast; ring,
    Int.toNat_natCast, prod_const, card_range, Nat.descFactorial_eq_prod_range, Nat.add_comm 1 i]
  push_cast
  congr 1
  refine prod_congr rfl fun k hk => ?_
  rw [Nat.cast_sub (by have := mem_range.1 hk; omega)]

/-- **The exponent's denominator.** -/
theorem ev_denEE (hD : σ.s 43 = D) : (denEE ℓ₀ r₀).ev [] σ = denE D ℓ₀ r₀ := by
  simp only [denEE, ev_qT, ev_denME hD, ev_qm, ev_qP, ev_qc, ev_qL, List.getD_cons_zero, List.getD_cons_succ,
    Int.toNat_natCast, prod_const, card_range, denE]
  rw [ev_factE (n := r₀) (by simp)]

end Values

/-! ### Side conditions -/

section Side

variable {ℓ₀ r₀ : ℕ} {σ : St 96 24} {L K μ : ℕ}

/-- The sizes of the cumulant block. -/
structure CumB (ℓ₀ r₀ : ℕ) (μs : ℕ → ℤ) (D : ℤ) (L K μ : ℕ) : Prop where
  hK : ℓ₀ + r₀ + 1 ≤ K
  hKμ : K ≤ 2 ^ μ
  hc : ℓ₀ + r₀ + 1 ≤ 2 ^ μ
  hL : r₀ + 1 ≤ L
  hMU : ∀ s ≤ r₀, |μs s| ≤ 2 ^ μ
  hKAP : ∀ r ≤ r₀, |cumZ μs r| ≤ 2 ^ μ
  hD : |D| ≤ 2 ^ μ

theorem CumB.lit {μs : ℕ → ℤ} {D : ℤ} (B : CumB ℓ₀ r₀ μs D L K μ) {v : ℕ} (hv : v ≤ ℓ₀ + r₀ + 1) :
    |(v : ℤ)| ≤ 2 ^ μ := leaf_nat (le_trans hv B.hc)

theorem Sd_factE {μs : ℕ → ℤ} {D : ℤ} (B : CumB ℓ₀ r₀ μs D L K μ) {ρ : List ℤ} {e : E} {n : ℕ}
    (hSe : e.Sd L K μ ρ σ) (he : e.ev ρ σ = n) (hn : n ≤ ℓ₀ + r₀) : (factE e).Sd L K μ ρ σ := by
  simp only [factE, Sd_qP, Sd_qa, Sd_qL, Sd_qc, true_and, he, Int.toNat_natCast]
  exact ⟨hSe, by have := B.hK; omega, fun _ _ => by simpa using B.lit (v := 1) (by omega)⟩

theorem Sd_kapEnt {μs : ℕ → ℤ} {D : ℤ} (B : CumB ℓ₀ r₀ μs D L K μ) {r : ℕ} (hr : r ≤ r₀)
    (hMU : ∀ s ≤ r₀, σ.A 13 s = μs s) (hprev : ∀ i < r, σ.A 19 i = cumZ μs i) :
    (kapEnt).Sd L K μ [(r : ℤ)] σ := by
  simp only [kapEnt, Sd_qI, Sd_qL, true_and, ev_qL, List.getD_cons_zero]
  refine ⟨fun hr0 => ?_, fun _ => by simpa using B.lit (v := 0) (by omega)⟩
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · exact absurd (by rw [h]; rfl) hr0
    · exact h
  have e1 : (qs (qL 0) (qc 1)).ev [(r : ℤ)] σ = ((r - 1 : ℕ) : ℤ) := by
    simp only [ev_qs, ev_qL, ev_qc, List.getD_cons_zero]; rw [Nat.cast_sub hr1]; push_cast; ring
  simp only [Sd_qT, Sd_qs, Sd_qL, Sd_qc, true_and, e1]
  refine ⟨by simpa using B.lit (v := 1) (by omega), ?_, ?_⟩
  · simp only [Sd_qg, Sd_qL, ev_qL, List.getD_cons_succ, List.getD_cons_zero, true_and, Int.toNat_natCast,
      hMU r hr]
    exact ⟨by positivity, by exact_mod_cast (show r < L by have := B.hL; omega), B.hMU r hr⟩
  · simp only [Sd_qS, Sd_qL, ev_qL, List.getD_cons_zero, Int.toNat_natCast, true_and]
    refine ⟨by have := B.hK; omega, fun s hs => ?_⟩
    have hs1 : (qL 1).ev [(s : ℤ), ((r - 1 : ℕ) : ℤ), (r : ℤ)] σ = ((r - 1 : ℕ) : ℤ) := rfl
    have hs0 : (qL 0).ev [(s : ℤ), ((r - 1 : ℕ) : ℤ), (r : ℤ)] σ = (s : ℤ) := rfl
    have hsd : (qs (qL 1) (qL 0)).ev [(s : ℤ), ((r - 1 : ℕ) : ℤ), (r : ℤ)] σ = ((r - 1 - s : ℕ) : ℤ) := by
      simp only [ev_qs, hs1, hs0]; exact (Nat.cast_sub (show s ≤ r - 1 by omega)).symm
    have hs2 : (qa (qL 0) (qc 1)).ev [(s : ℤ), ((r - 1 : ℕ) : ℤ), (r : ℤ)] σ = ((s + 1 : ℕ) : ℤ) := by
      simp only [ev_qa, hs0, ev_qc]; push_cast; ring
    simp only [Sd_qm, Sd_qg, binE, Sd_qdv, ev_qm, hs2, hsd, Int.toNat_natCast, ev_factE hs0, ev_factE hsd]
    rw [hprev _ (by omega), hMU _ (by omega)]
    have l1 : |(1 : ℤ)| ≤ 2 ^ μ := by simpa using B.lit (v := 1) (by omega)
    exact ⟨⟨⟨Sd_factE B trivial hs1 (by omega), ⟨Sd_factE B trivial hs0 (by omega),
      Sd_factE B (by simp only [Sd_qs, Sd_qL, and_self]) hsd (by omega)⟩, by positivity⟩,
      by simp only [Sd_qa, Sd_qL, Sd_qc, true_and]; exact l1, by positivity,
      by exact_mod_cast (show s + 1 < L by have := B.hL; omega), B.hKAP _ (by omega)⟩,
      by simp only [Sd_qs, Sd_qL, and_self], by positivity,
      by exact_mod_cast (show r - 1 - s < L by have := B.hL; omega), B.hMU _ (by omega)⟩

theorem Sd_denME {μs : ℕ → ℤ} {D : ℤ} (B : CumB ℓ₀ r₀ μs D L K μ) (hD : σ.s 43 = D) {ρ : List ℤ} :
    (denME ℓ₀).Sd L K μ ρ σ := by
  simp only [denME, Sd_qm, Sd_qP, Sd_qc, Sd_qv, ev_qc, Int.toNat_natCast, hD]
  exact ⟨⟨B.lit (by omega), by have := B.hK; omega, fun _ _ => B.hD⟩,
    Sd_factE B (B.lit (by omega)) (n := ℓ₀) (by simp) (by omega)⟩

theorem Sd_numEE {μs : ℕ → ℤ} {D : ℤ} (B : CumB ℓ₀ r₀ μs D L K μ) (hD : σ.s 43 = D)
    (hK : ∀ i < r₀ + 1, σ.A 19 i = cumZ μs i) : (numEE ℓ₀ r₀).Sd L K μ [] σ := by
  simp only [numEE, Sd_qT, Sd_qS, Sd_qc, ev_qc, Int.toNat_natCast]
  refine ⟨Sd_denME B hD, B.lit (by omega), by have := B.hK; omega, fun i hi => ?_⟩
  have hc : ((r₀ : ℤ) - i - 1) = ((r₀ - (i + 1) : ℕ) : ℤ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  simp only [Sd_qm, Sd_qg, Sd_qa, Sd_qL, Sd_qc, Sd_qP, Sd_qs, true_and, ev_qa, ev_qL, ev_qc, ev_qs,
    List.getD_cons_zero, hc, Int.toNat_natCast]
  rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast, hK _ (by omega)]
  have l1 : |(1 : ℤ)| ≤ 2 ^ μ := by simpa using B.lit (v := 1) (by omega)
  have lr : |(r₀ : ℤ)| ≤ 2 ^ μ := B.lit (by omega)
  exact ⟨⟨⟨l1, by positivity, by exact_mod_cast (show i + 1 < L by have := B.hL; omega), B.hKAP _ (by omega)⟩,
    ⟨⟨lr, trivial⟩, l1⟩, by have := B.hK; omega, fun _ _ => trivial⟩,
    ⟨⟨lr, trivial⟩, l1⟩, by have := B.hK; omega, fun _ _ => ⟨lr, trivial⟩⟩

theorem Sd_denEE {μs : ℕ → ℤ} {D : ℤ} (B : CumB ℓ₀ r₀ μs D L K μ) (hD : σ.s 43 = D) :
    (denEE ℓ₀ r₀).Sd L K μ [] σ := by
  simp only [denEE, Sd_qT, Sd_qm, Sd_qP, Sd_qc, Sd_qL, ev_qc, Int.toNat_natCast, true_and]
  exact ⟨Sd_denME B hD, ⟨B.lit (by omega), by have := B.hK; omega, fun _ _ => trivial⟩,
    Sd_factE B (B.lit (by omega)) (n := r₀) (by simp) (by omega)⟩

end Side

/-! ### The program -/

/-- **The cumulant block**: the table of cumulants (array `19`), the exponent's numerator (`48`) and denominator
(`49`). -/
def cumP (ℓ₀ r₀ : ℕ) : HS 96 24 :=
  .seq (asgP 46 76 (qc ((r₀ + 1 : ℕ) : ℤ))) (.seq (tabP 47 46 19 76 kapEnt)
    (.seq (asgP 48 76 (numEE ℓ₀ r₀)) (asgP 49 76 (denEE ℓ₀ r₀))))

theorem cum_chk (ℓ₀ r₀ : ℕ) : kapEnt.gv 76 = true ∧ kapEnt.lc 1 = true ∧ 76 + kapEnt.dep ≤ 96 ∧ kapEnt.ni = true ∧
    (numEE ℓ₀ r₀).gv 76 = true ∧ (numEE ℓ₀ r₀).lc 0 = true ∧ 76 + (numEE ℓ₀ r₀).dep ≤ 96 ∧ (numEE ℓ₀ r₀).ni = true ∧
    (denEE ℓ₀ r₀).gv 76 = true ∧ (denEE ℓ₀ r₀).lc 0 = true ∧ 76 + (denEE ℓ₀ r₀).dep ≤ 96 ∧ (denEE ℓ₀ r₀).ni = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩ <;>
  simp [kapEnt, numEE, denEE, denME, binE, factE, qT, qdv, qo, qL, qc, qI, ql, qe, qS, qP, qv, qs, qa, qm, qg, Ex.dep]

/-- The bounds on `O` for the cumulant block. -/
structure CumO (ℓ₀ r₀ K μ O : ℕ) : Prop where
  hk : (2 : ℤ) ^ (μ * kapEnt.WA K) < O
  hn : (2 : ℤ) ^ (μ * (numEE ℓ₀ r₀).WA K) < O
  hd : (2 : ℤ) ^ (μ * (denEE ℓ₀ r₀).WA K) < O
  hc : (2 : ℤ) ^ (μ * 2) < O

/-- A predicate on the variables outside `46..49` (below `76`) and the arrays other than `19`. -/
def CumStable (R : St 96 24 → Prop) : Prop :=
  ∀ σ τ, R σ → (∀ y : Fin 96, (y.val < 46 ∨ (49 < y.val ∧ y.val < 76)) → τ.s y = σ.s y) →
    (∀ B, B ≠ 19 → τ.A B = σ.A B) → R τ

/-- The operation count of the cumulant block. -/
def cumS (ℓ₀ r₀ K L : ℕ) : ℕ :=
  ((qc ((r₀ + 1 : ℕ) : ℤ)).cb K L + 80) + ((20 + (r₀ + 1) * (kapEnt.cb K L + 160 + 12 * L + 12)) +
    (((numEE ℓ₀ r₀).cb K L + 80) + ((denEE ℓ₀ r₀).cb K L + 80)))

/-- **The cumulant block** computes `numE` and `denE` from the moments in array `13`. -/
theorem cumP_HT {O : ℕ} (hO1 : 1 ≤ O) {ℓ₀ r₀ : ℕ} {μs : ℕ → ℤ} {D : ℤ} {L K μ : ℕ}
    (B : CumB ℓ₀ r₀ μs D L K μ) (HO : CumO ℓ₀ r₀ K μ O) (hμ1 : 1 ≤ μ) {R : St 96 24 → Prop} (hR : CumStable R)
    (hRD : ∀ σ, R σ → σ.s 43 = D) (hRM : ∀ σ, R σ → ∀ s ≤ r₀, σ.A 13 s = μs s) :
    HT O L R (cumP ℓ₀ r₀)
      (fun σ => (R σ ∧ σ.s 48 = ∑ r ∈ Icc 1 r₀, cumZ μs r * denM D ℓ₀ ^ (r₀ - r) * (r₀.descFactorial (r₀ - r) : ℤ)) ∧
        σ.s 49 = denE D ℓ₀ r₀) (cumS ℓ₀ r₀ K L) := by
  obtain ⟨kg, kl, kd, kn, ng, nl, nd, nn, dg, dl, dd, dn⟩ := cum_chk ℓ₀ r₀
  have hμO : 2 ^ μ < O := by
    have := lt_of_le_of_lt (two_pow_mono (show μ ≤ μ * 2 by omega)) HO.hc; exact_mod_cast this
  have hr1 : r₀ + 1 ≤ 2 ^ μ := le_trans (by omega) B.hc
  -- the count
  have a0 : HT O L R (asgP 46 76 (qc ((r₀ + 1 : ℕ) : ℤ)))
      (fun τ => R τ ∧ τ.s 46 = ((r₀ + 1 : ℕ) : ℤ)) ((qc ((r₀ + 1 : ℕ) : ℤ)).cb K L + 80) :=
    asg_HT hO1 76 K 76 46 (qc ((r₀ + 1 : ℕ) : ℤ)) R R _ rfl rfl le_rfl (by simp [qc, Ex.dep])
      (fun σ h => ⟨Ex.ok_of_sdW rfl hμ1 (Ex.envB0 μ) B.hKμ (leaf_nat hr1) (Ex.envZ0 μ)
        (lt_of_le_of_lt (two_pow_mono (by simp [qc, Ex.WA]; omega)) HO.hc), rfl, h⟩)
      (fun σ τ h hs hA => hR σ τ h (fun y hy => hs y (by omega) (by rintro rfl; simp at hy))
        (fun B _ => congrFun hA B))
  -- the table
  have t1 : HT O L (fun τ => R τ ∧ τ.s 46 = ((r₀ + 1 : ℕ) : ℤ)) (tabP 47 46 19 76 kapEnt)
      (fun τ => (R τ ∧ τ.s 46 = ((r₀ + 1 : ℕ) : ℤ)) ∧ ∀ j < r₀ + 1, τ.A 19 j = cumZ μs j)
      (20 + (r₀ + 1) * (kapEnt.cb K L + 160 + 12 * L + 12)) :=
    tab_HT hO1 76 K 76 47 46 19 kapEnt _ (fun r => cumZ μs r) _ kg kl le_rfl (by decide) (by decide) kd
      (fun τ h => h.2) (by omega) B.hL
      (fun σ τ h hs hA => ⟨hR σ τ h.1 (fun y hy => hs y (by omega) (by rintro rfl; simp at hy)) hA,
        (hs 46 (by decide) (by decide)).trans h.2⟩)
      fun j hj σ h hx hprev => ⟨Ex.ok_of_sdW kn hμ1 (Ex.envB1 μ) B.hKμ (Sd_kapEnt B (by omega) (hRM σ h.1) hprev)
        (Ex.env1 (by omega)) HO.hk, ev_kapEnt μs (fun s hs => hRM σ h.1 s (by omega)) hprev⟩
  -- the numerator and the denominator
  have a1 : HT O L (fun τ => (R τ ∧ τ.s 46 = ((r₀ + 1 : ℕ) : ℤ)) ∧ ∀ j < r₀ + 1, τ.A 19 j = cumZ μs j)
      (asgP 48 76 (numEE ℓ₀ r₀))
      (fun τ => R τ ∧ τ.s 48 = ∑ r ∈ Icc 1 r₀, cumZ μs r * denM D ℓ₀ ^ (r₀ - r) * (r₀.descFactorial (r₀ - r) : ℤ))
      ((numEE ℓ₀ r₀).cb K L + 80) :=
    asg_HT hO1 76 K 76 48 (numEE ℓ₀ r₀) _ R _ ng nl le_rfl nd
      (fun σ ⟨⟨h, _⟩, hk⟩ => ⟨Ex.ok_of_sdW nn hμ1 (Ex.envB0 μ) B.hKμ (Sd_numEE B (hRD σ h) hk) (Ex.envZ0 μ) HO.hn,
        ev_numEE μs (hRD σ h) hk, h⟩)
      (fun σ τ h hs hA => hR σ τ h (fun y hy => hs y (by omega) (by rintro rfl; simp at hy))
        (fun B _ => congrFun hA B))
  have a2 : HT O L (fun τ => R τ ∧ τ.s 48 = ∑ r ∈ Icc 1 r₀, cumZ μs r * denM D ℓ₀ ^ (r₀ - r) *
        (r₀.descFactorial (r₀ - r) : ℤ)) (asgP 49 76 (denEE ℓ₀ r₀))
      (fun τ => (R τ ∧ τ.s 48 = ∑ r ∈ Icc 1 r₀, cumZ μs r * denM D ℓ₀ ^ (r₀ - r) * (r₀.descFactorial (r₀ - r) : ℤ)) ∧
        τ.s 49 = denE D ℓ₀ r₀) ((denEE ℓ₀ r₀).cb K L + 80) :=
    asg_HT hO1 76 K 76 49 (denEE ℓ₀ r₀) _ _ _ dg dl le_rfl dd
      (fun σ h => ⟨Ex.ok_of_sdW dn hμ1 (Ex.envB0 μ) B.hKμ (Sd_denEE B (hRD σ h.1)) (Ex.envZ0 μ) HO.hd,
        ev_denEE (hRD σ h.1), h⟩)
      (fun σ τ h hs hA => ⟨hR σ τ h.1 (fun y hy => hs y (by omega) (by rintro rfl; simp at hy))
        (fun B _ => congrFun hA B), (hs 48 (by decide) (by decide)).trans h.2⟩)
  exact HT.seq hO1 a0 (HT.seq hO1 t1 (HT.seq hO1 a1 a2))

end HL

end RM

end RegularSampling
