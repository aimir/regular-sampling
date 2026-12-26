/-
  Certified numerics on the machine: the correction product `K_m` as an exact fraction (layout `HS 96 24`).

  With `c_p = a/b` and the cutoff `m₁` as constants and `m` in `0`:
  `K_m = ∏_{m₁ < k ≤ m} (k² + 1)(b k³ + a) b(k−1)³ / (k² · b k³ · (b(k−1)³ − a))`, numerator into `55`, denominator into
  `56` (`kProg_HT`).
-/
import RegularSampling.Machine.RM.FpFB

namespace RegularSampling

namespace RM

namespace HL

open Num Finset

section K

variable (a b m₁ : ℕ)

/-- The numerator and denominator factors at `k`. -/
def kfN (k : ℕ) : ℤ := ((k : ℤ) * k + 1) * (b * k * k * k + a) * (b * ((k : ℤ) - 1) * ((k : ℤ) - 1) * ((k : ℤ) - 1))
def kfD (k : ℕ) : ℤ := ((k : ℤ) * k) * (b * k * k * k) * (b * ((k : ℤ) - 1) * ((k : ℤ) - 1) * ((k : ℤ) - 1) - a)

/-- The products. -/
def kN (m : ℕ) : ℤ := ∏ i ∈ range (m - m₁), kfN a b (m₁ + 1 + i)
def kD (m : ℕ) : ℤ := ∏ i ∈ range (m - m₁), kfD a b (m₁ + 1 + i)

/-- The factor with the local `k` (index `0`). -/
def kfNE : E := qm (qm (qa (qm (qL 0) (qL 0)) (qc 1)) (qa (qm (qm (qm (qc b) (qL 0)) (qL 0)) (qL 0)) (qc a)))
  (qm (qm (qm (qc b) (qs (qL 0) (qc 1))) (qs (qL 0) (qc 1))) (qs (qL 0) (qc 1)))
def kfDE : E := qm (qm (qm (qL 0) (qL 0)) (qm (qm (qm (qc b) (qL 0)) (qL 0)) (qL 0)))
  (qs (qm (qm (qm (qc b) (qs (qL 0) (qc 1))) (qs (qL 0) (qc 1))) (qs (qL 0) (qc 1))) (qc a))

def kNE : E := qP (qs (qv 0) (qc m₁)) (qT (qa (qL 0) (qc (m₁ + 1))) (kfNE a b))
def kDE : E := qP (qs (qv 0) (qc m₁)) (qT (qa (qL 0) (qc (m₁ + 1))) (kfDE a b))

theorem k_chk : (kNE a b m₁).gv 76 = true ∧ (kNE a b m₁).lc 0 = true ∧ 76 + (kNE a b m₁).dep ≤ 96 ∧
    (kNE a b m₁).ni = true ∧ (kDE a b m₁).gv 76 = true ∧ (kDE a b m₁).lc 0 = true ∧
    76 + (kDE a b m₁).dep ≤ 96 ∧ (kDE a b m₁).ni = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩ <;>
  simp [kNE, kDE, kfNE, kfDE, qc, qP, qv, qm, qa, qs, qL, qT, Ex.dep]

theorem kNE_ev {σ : St 96 24} {m : ℕ} (h0 : σ.s 0 = m) : (kNE a b m₁).ev [] σ = kN a b m₁ m := by
  simp only [kNE, kfNE, ev_qP, ev_qT, ev_qm, ev_qa, ev_qs, ev_qc, ev_qv, ev_qL, List.getD_cons_zero, h0]
  rw [show ((m : ℤ) - m₁).toNat = m - m₁ by omega, kN]
  refine prod_congr rfl fun i _ => ?_
  simp only [kfN]; push_cast; ring

theorem kDE_ev {σ : St 96 24} {m : ℕ} (h0 : σ.s 0 = m) : (kDE a b m₁).ev [] σ = kD a b m₁ m := by
  simp only [kDE, kfDE, ev_qP, ev_qT, ev_qm, ev_qa, ev_qs, ev_qc, ev_qv, ev_qL, List.getD_cons_zero, h0]
  rw [show ((m : ℤ) - m₁).toNat = m - m₁ by omega, kD]
  refine prod_congr rfl fun i _ => ?_
  simp only [kfD]; push_cast; ring

/-- The size hypotheses of the block. -/
structure KB (m K μ : ℕ) : Prop where
  hμ1 : 1 ≤ μ
  hKμ : K ≤ 2 ^ μ
  hmK : m ≤ K
  ha : a ≤ 2 ^ μ
  hb : b ≤ 2 ^ μ
  hm₁ : m₁ + 1 ≤ 2 ^ μ

theorem kNE_sd {σ : St 96 24} {m K μ L : ℕ} (h0 : σ.s 0 = m) (B : KB a b m₁ m K μ) :
    (kNE a b m₁).Sd L K μ [] σ := by
  have l1 : |(1 : ℤ)| ≤ 2 ^ μ := by rw [abs_one]; exact one_le_pow₀ (by norm_num)
  have hmK := B.hmK
  have hm : |(m : ℤ)| ≤ 2 ^ μ := leaf_nat (le_trans B.hmK B.hKμ)
  have hm1 : |(m₁ : ℤ)| ≤ 2 ^ μ := leaf_nat (by have := B.hm₁; omega)
  simp only [kNE, kfNE, Sd_qP, Sd_qT, Sd_qm, Sd_qa, Sd_qs, Sd_qc, Sd_qv, Sd_qL, ev_qs, ev_qv, ev_qc, h0]
  exact ⟨⟨hm, hm1⟩, by omega, fun i _ => ⟨⟨trivial, leaf_nat B.hm₁⟩, ⟨⟨⟨trivial, trivial⟩, l1⟩,
    ⟨⟨⟨leaf_nat B.hb, trivial⟩, trivial⟩, trivial⟩, leaf_nat B.ha⟩, ⟨⟨leaf_nat B.hb, trivial, l1⟩, trivial, l1⟩,
    trivial, l1⟩⟩

theorem kDE_sd {σ : St 96 24} {m K μ L : ℕ} (h0 : σ.s 0 = m) (B : KB a b m₁ m K μ) :
    (kDE a b m₁).Sd L K μ [] σ := by
  have l1 : |(1 : ℤ)| ≤ 2 ^ μ := by rw [abs_one]; exact one_le_pow₀ (by norm_num)
  have hmK := B.hmK
  have hm : |(m : ℤ)| ≤ 2 ^ μ := leaf_nat (le_trans B.hmK B.hKμ)
  have hm1 : |(m₁ : ℤ)| ≤ 2 ^ μ := leaf_nat (by have := B.hm₁; omega)
  simp only [kDE, kfDE, Sd_qP, Sd_qT, Sd_qm, Sd_qa, Sd_qs, Sd_qc, Sd_qv, Sd_qL, ev_qs, ev_qv, ev_qc, h0]
  exact ⟨⟨hm, hm1⟩, by omega, fun i _ => ⟨⟨trivial, leaf_nat B.hm₁⟩, ⟨⟨trivial, trivial⟩,
    ⟨⟨leaf_nat B.hb, trivial⟩, trivial⟩, trivial⟩, ⟨⟨⟨leaf_nat B.hb, trivial, l1⟩, trivial, l1⟩, trivial, l1⟩,
    leaf_nat B.ha⟩⟩

/-- **The `K_m` block.** -/
def kProg : HS 96 24 := .seq (asgP 55 76 (kNE a b m₁)) (asgP 56 76 (kDE a b m₁))

/-- The operation count of the block. -/
def kS (K L : ℕ) : ℕ := ((kNE a b m₁).cb K L + 80) + ((kDE a b m₁).cb K L + 80)

theorem kProg_HT {O : ℕ} (hO1 : 1 ≤ O) {m K μ L : ℕ} (B : KB a b m₁ m K μ)
    (hON : (2 : ℤ) ^ (μ * (kNE a b m₁).WA K) < O) (hOD : (2 : ℤ) ^ (μ * (kDE a b m₁).WA K) < O)
    {R : St 96 24 → Prop} (hR : VStable {55, 56} R) (hRv : ∀ σ, R σ → σ.s 0 = m) :
    HT O L R (kProg a b m₁) (fun σ => R σ ∧ σ.s 55 = kN a b m₁ m ∧ σ.s 56 = kD a b m₁ m) (kS a b m₁ K L) := by
  obtain ⟨ng, nl, nd, nn, dg, dl, dd, dn⟩ := k_chk a b m₁
  have a1 : HT O L R (asgP 55 76 (kNE a b m₁)) (fun τ => R τ ∧ τ.s 55 = kN a b m₁ m) ((kNE a b m₁).cb K L + 80) :=
    asg_HT hO1 76 K 76 55 _ R R _ ng nl le_rfl nd
      (fun σ h => ⟨Ex.ok_of_sdW nn B.hμ1 (Ex.envB0 μ) B.hKμ (kNE_sd a b m₁ (hRv σ h) B) (Ex.envZ0 μ) hON,
        kNE_ev a b m₁ (hRv σ h), h⟩) (hR.asg 55 (by simp))
  have a2 : HT O L (fun τ => R τ ∧ τ.s 55 = kN a b m₁ m) (asgP 56 76 (kDE a b m₁))
      (fun τ => (R τ ∧ τ.s 55 = kN a b m₁ m) ∧ τ.s 56 = kD a b m₁ m) ((kDE a b m₁).cb K L + 80) :=
    asg_HT hO1 76 K 76 56 _ _ _ _ dg dl le_rfl dd
      (fun σ h => ⟨Ex.ok_of_sdW dn B.hμ1 (Ex.envB0 μ) B.hKμ (kDE_sd a b m₁ (hRv σ h.1) B) (Ex.envZ0 μ) hOD,
        kDE_ev a b m₁ (hRv σ h.1), h⟩)
      (fun σ τ h hs hA => ⟨hR.asg 56 (by simp) σ τ h.1 hs hA, (hs 55 (by decide) (by decide)).trans h.2⟩)
  exact (HT.seq hO1 a1 a2).post fun τ h => ⟨h.1.1, h.1.2, h.2⟩

end K

end HL

end RM

end RegularSampling
