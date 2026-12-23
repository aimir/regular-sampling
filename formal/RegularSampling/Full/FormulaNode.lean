/-
  V.3 (i) (formula validity): a node whose residual sequence has a bulk near `D = λ(m − 1)` and banded outliers
  satisfies II.1 (TAME-λ for tameness, plus density bounds), and so do a formula node and all of its children.
-/
import RegularSampling.Full.Design
import RegularSampling.Full.Tilt
import RegularSampling.Full.Queue
import RegularSampling.Analysis.TameLambda
import RegularSampling.Analysis.IM1Tame
import RegularSampling.Full.NearRare

namespace RegularSampling

namespace FormulaNode

open Finset RegNode

variable {n : ℕ}

/-- **Bulk and banded outliers give II.1.** A node with a bulk `Bk` of `≥ (1 − δ)m` vertices within `ηD` of
`D = l(m − 1)`, whose other vertices have ratio in `[ε′, K′]` and co-ratio `≥ ε′`, satisfies II.1 with
`C = 2C₁ + 2` under TAME-λ's conditions, `η ≤ 1/10`, `δK′ ≤ 1/10`, `B m^{σ−1} ≤ l/4` and an even degree sum. -/
theorem band_IIone (d : ℕ) (c : RegNode n) (l ε' K' η δ B σ : ℝ) (Bk : Finset (Fin n))
    (hm6 : 6 ≤ c.m) (hl0 : 0 < l) (hl : l ≤ 1 / 2) (hε'0 : 0 < ε') (hε' : ε' ≤ 1 / 2) (hK' : 1 ≤ K')
    (hBk : Bk ⊆ c.residual) (hcard : (1 - δ) * c.m ≤ Bk.card)
    (hbulk : ∀ j ∈ Bk, |(c.resDeg d j : ℝ) - l * ((c.m : ℝ) - 1)| ≤ η * (l * ((c.m : ℝ) - 1)))
    (hout : ∀ j ∈ c.residual, j ∉ Bk → ε' ≤ (c.resDeg d j : ℝ) / (l * ((c.m : ℝ) - 1)) ∧
      (c.resDeg d j : ℝ) / (l * ((c.m : ℝ) - 1)) ≤ K' ∧
      ε' ≤ (((c.m : ℝ) - 1) - c.resDeg d j) / ((1 - l) * ((c.m : ℝ) - 1)))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε' / 8) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10) (hm' : 1 / (c.m : ℝ) ≤ ε' / 16)
    (hδK : δ * K' ≤ 1 / 10)
    (hζ : (2 * η + 2 * δ + 3 * δ * Real.exp (2 * (Real.log (K' / ε') + Real.log (1 / ε') + 2))) * 2 ^ 10 *
      Real.exp (10 * (Real.log (K' / ε') + Real.log (1 / ε') + 2) + 10) < 1)
    (hB : B * (c.m : ℝ) ^ (σ - 1) ≤ l / 4) (heven : Even (∑ i ∈ c.residual, c.resDeg d i)) :
    IM.IIone σ B (2 * (Real.log (K' / ε') + Real.log (1 / ε') + 2) + 2) (FullParams.resSeq d c) := by
  classical
  set e := c.residual.orderIsoOfFin (k := c.m) rfl with he
  have hres : ∀ i, FullParams.resSeq d c i = c.resDeg d (e i) := fun i => rfl
  set Bk' : Finset (Fin c.m) := univ.filter fun i => (e i : Fin n) ∈ Bk with hBk'
  have hcardB : Bk'.card = Bk.card := by
    refine card_bij' (fun i _ => (e i : Fin n)) (fun j hj => e.symm ⟨j, hBk hj⟩) ?_ ?_ ?_ ?_
    · intro i hi; simpa [hBk'] using hi
    · intro j hj; simp [hBk', hj]
    · intro i _; simp
    · intro j _; simp
  set D := l * ((c.m : ℝ) - 1) with hD
  have hm6r : (6 : ℝ) ≤ c.m := by exact_mod_cast hm6
  have hm1 : (0 : ℝ) < (c.m : ℝ) - 1 := by linarith
  have hDpos : 0 < D := mul_pos hl0 hm1
  have htame := IM.tame_lambda hm6 (FullParams.resSeq d c) l ε' K' η δ hl0 hl hε'0 hε' hK' Bk'
    (by rw [hcardB]; exact hcard) (fun i hi => by
      rw [hres]; exact hbulk _ (by simpa [hBk'] using hi))
    (fun i hi => by
      rw [hres]; exact hout _ (e i).2 (by simpa [hBk'] using hi))
    hδ0 hδ hη0 (by linarith) hm' hζ
  -- density
  have hden : IM.density (IM.completeHost c.m) (FullParams.resSeq d c) =
      (∑ j, (FullParams.resSeq d c j : ℝ)) / ((c.m : ℝ) * ((c.m : ℝ) - 1)) := by
    unfold IM.density
    congr 1
    rw [sum_congr rfl fun j _ => by rw [RowDom.hostDeg_complete], sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have : 1 ≤ c.m := by omega
    rw [Nat.cast_sub this, Nat.cast_one]
  have hout' : ∀ i, (e i : Fin n) ∉ Bk → (FullParams.resSeq d c i : ℝ) ≤ K' * D := fun i hi => by
    have h := (hout _ (e i).2 hi).2.1
    rw [div_le_iff₀ hDpos] at h; rw [hres]; exact h
  have hup : ∀ i, (FullParams.resSeq d c i : ℝ) ≤ (1 + η) * D + if i ∈ Bk' then 0 else K' * D := fun i => by
    by_cases hi : (e i : Fin n) ∈ Bk
    · have h := (abs_le.1 (hbulk _ hi)).2
      have hi' : i ∈ Bk' := by simp [hBk', hi]
      simp only [hi', ↓reduceIte, hres]; linarith
    · have hi' : i ∉ Bk' := by simp [hBk', hi]
      simp only [hi', ↓reduceIte]
      have := hout' i hi
      nlinarith
  have hlow : ∀ i, (if i ∈ Bk' then (1 - η) * D else 0) ≤ (FullParams.resSeq d c i : ℝ) := fun i => by
    by_cases hi : i ∈ Bk'
    · simp only [hi, ↓reduceIte]
      have hi' : (e i : Fin n) ∈ Bk := by simpa [hBk'] using hi
      have h := (abs_le.1 (hbulk _ hi')).1
      rw [hres]; linarith
    · simp only [hi, ↓reduceIte]; positivity
  have hcompl : ((univ.filter fun i => i ∉ Bk').card : ℝ) ≤ δ * c.m := by
    have h1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin c.m))) (fun i => i ∈ Bk')
    rw [card_univ, Fintype.card_fin] at h1
    have h2 : (univ.filter fun i => i ∈ Bk') = Bk' := by ext i; simp
    rw [h2] at h1
    have h3 : ((univ.filter fun i => i ∉ Bk').card : ℝ) = c.m - Bk'.card := by
      have h4 := congrArg (Nat.cast (R := ℝ)) h1
      push_cast at h4; linarith
    rw [h3, hcardB]; linarith
  have hsum_hi : ∑ j, (FullParams.resSeq d c j : ℝ) ≤ (c.m : ℝ) * ((1 + η) * D) + δ * c.m * (K' * D) := by
    calc ∑ j, (FullParams.resSeq d c j : ℝ) ≤ ∑ j : Fin c.m, ((1 + η) * D + if j ∈ Bk' then 0 else K' * D) :=
          sum_le_sum fun j _ => hup j
      _ = (c.m : ℝ) * ((1 + η) * D) + ((univ.filter fun i => i ∉ Bk').card : ℝ) * (K' * D) := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite, sum_const_zero,
            zero_add, sum_const, nsmul_eq_mul]
      _ ≤ (c.m : ℝ) * ((1 + η) * D) + δ * c.m * (K' * D) := by
          gcongr
  have hsum_lo : (1 - δ) * c.m * ((1 - η) * D) ≤ ∑ j, (FullParams.resSeq d c j : ℝ) := by
    calc (1 - δ) * c.m * ((1 - η) * D) ≤ (Bk'.card : ℝ) * ((1 - η) * D) := by
          rw [hcardB]; exact mul_le_mul_of_nonneg_right hcard (by nlinarith)
      _ = ∑ j : Fin c.m, (if j ∈ Bk' then (1 - η) * D else 0) := by
          rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum fun j _ => hlow j
  have hmpos : (0 : ℝ) < c.m := by linarith
  have hMD : 0 < (c.m : ℝ) * ((c.m : ℝ) - 1) := mul_pos hmpos hm1
  have hδ16 : δ ≤ 1 / 16 := by linarith
  have hhi : IM.density (IM.completeHost c.m) (FullParams.resSeq d c) ≤ 3 / 5 := by
    rw [hden, div_le_iff₀ hMD]
    have e1 : (c.m : ℝ) * ((1 + η) * D) + δ * c.m * (K' * D) = (c.m : ℝ) * ((c.m : ℝ) - 1) * l * (1 + η + δ * K') := by
      rw [hD]; ring
    have e2 : l * (1 + η + δ * K') ≤ 3 / 5 := by nlinarith
    nlinarith
  have hlo : l / 2 ≤ IM.density (IM.completeHost c.m) (FullParams.resSeq d c) := by
    rw [hden, le_div_iff₀ hMD]
    have e1 : (1 - δ) * c.m * ((1 - η) * D) = (c.m : ℝ) * ((c.m : ℝ) - 1) * (l * ((1 - δ) * (1 - η))) := by
      rw [hD]; ring
    have e3 : 1 / 2 ≤ (1 - δ) * (1 - η) := by nlinarith
    have e2 : l / 2 ≤ l * ((1 - δ) * (1 - η)) := by
      have := mul_le_mul_of_nonneg_left e3 hl0.le; linarith
    nlinarith
  refine ⟨?_, htame, hhi, ?_⟩
  · rw [show (∑ j, FullParams.resSeq d c j) = ∑ i ∈ c.residual, c.resDeg d i from RowDom.sum_resSeq d c]
    exact heven
  · unfold IM.bigLambda
    have h1 : 2 / 5 ≤ 1 - IM.density (IM.completeHost c.m) (FullParams.resSeq d c) := by linarith
    nlinarith

/-! ### Consequences of the design constraints -/

theorem tameC1_eq (ε K : ℚ) (hε : 0 < ε) :
    Real.log (4 * (K : ℝ) / ((ε : ℝ) / 4)) + Real.log (1 / ((ε : ℝ) / 4)) + 2 = FullParams.tameC1 ε K := by
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  unfold FullParams.tameC1
  rw [show 4 * (K : ℝ) / ((ε : ℝ) / 4) = 16 * K / ε by field_simp; ring,
    show 1 / ((ε : ℝ) / 4) = 4 / ε by field_simp]

theorem tameC1_nonneg {ε K : ℚ} (hD : FullParams.Design ε K ηZ δZ B) :
    Real.log (16 * (K : ℝ) / ε) ≤ FullParams.tameC1 ε K ∧ 0 ≤ FullParams.tameC1 ε K := by
  have hε : (0 : ℝ) < ε := by exact_mod_cast hD.ε_pos
  have hε8 : (ε : ℝ) ≤ 1 / 8 := by have h := (Rat.cast_le (K := ℝ)).2 hD.ε_le; push_cast at h; exact h
  have hK : (2 : ℝ) ≤ K := by exact_mod_cast hD.K_ge
  have h1 : 0 ≤ Real.log (16 * (K : ℝ) / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; nlinarith)
  have h2 : 0 ≤ Real.log (4 / (ε : ℝ)) := Real.log_nonneg (by rw [le_div_iff₀ hε]; nlinarith)
  unfold FullParams.tameC1
  constructor <;> linarith

/-- The numerical consequences of `Design` used by TAME-λ at `(ε′, K′, η, δ) = (ε/4, 4K, 2η_Z, 2δ_Z)`. -/
theorem design_facts {ε K ηZ δZ B : ℚ} (hD : FullParams.Design ε K ηZ δZ B) :
    2 * (ηZ : ℝ) ≤ 1 / 10 ∧ 2 * (δZ : ℝ) * (4 * K) ≤ 1 / 10 ∧
    (2 * (2 * (ηZ : ℝ)) + 2 * (2 * δZ) + 3 * (2 * δZ) *
      Real.exp (2 * (Real.log (4 * (K : ℝ) / ((ε : ℝ) / 4)) + Real.log (1 / ((ε : ℝ) / 4)) + 2))) * 2 ^ 10 *
      Real.exp (10 * (Real.log (4 * (K : ℝ) / ((ε : ℝ) / 4)) + Real.log (1 / ((ε : ℝ) / 4)) + 2) + 10) < 1 := by
  rw [tameC1_eq ε K hD.ε_pos]
  have hz := hD.zeta
  push_cast at hz
  have hη : (0 : ℝ) < ηZ := by exact_mod_cast hD.ηZ_pos
  have hδ : (0 : ℝ) < δZ := by exact_mod_cast hD.δZ_pos
  have hε : (0 : ℝ) < ε := by exact_mod_cast hD.ε_pos
  have hε8 : (ε : ℝ) ≤ 1 / 8 := by have h := (Rat.cast_le (K := ℝ)).2 hD.ε_le; push_cast at h; exact h
  have hK : (2 : ℝ) ≤ K := by exact_mod_cast hD.K_ge
  obtain ⟨hC1, hC0⟩ := tameC1_nonneg hD
  set C₁ := FullParams.tameC1 ε K with hC₁
  have e10 : 1 ≤ Real.exp (10 * C₁ + 10) := Real.one_le_exp (by linarith)
  have e2 : 1 ≤ Real.exp (2 * C₁) := Real.one_le_exp (by linarith)
  have e2K : 128 * (K : ℝ) ≤ Real.exp (2 * C₁) := by
    have h1 : Real.exp (Real.log (16 * (K : ℝ) / ε)) = 16 * K / ε := Real.exp_log (by positivity)
    have h2 : Real.exp (Real.log (16 * (K : ℝ) / ε)) ≤ Real.exp (2 * C₁) := Real.exp_le_exp.2 (by linarith)
    have h3 : 128 * (K : ℝ) ≤ 16 * K / ε := by rw [le_div_iff₀ hε]; nlinarith
    linarith
  have hP : 0 ≤ (6 : ℝ) * δZ * Real.exp (2 * C₁) := by positivity
  set E := Real.exp (10 * C₁ + 10) with hE
  have hbase : (4 * (ηZ : ℝ) + 4 * δZ + 6 * δZ * Real.exp (2 * C₁)) * 2 ^ 10 * E < 1 := hz
  have hA : (4 * (ηZ : ℝ)) * 2 ^ 10 ≤ (4 * (ηZ : ℝ) + 4 * δZ + 6 * δZ * Real.exp (2 * C₁)) * 2 ^ 10 * E := by
    have : (4 * (ηZ : ℝ)) * 2 ^ 10 * 1 ≤ (4 * (ηZ : ℝ) + 4 * δZ + 6 * δZ * Real.exp (2 * C₁)) * 2 ^ 10 * E := by
      apply mul_le_mul _ e10 (by norm_num) (by positivity)
      nlinarith
    linarith
  have hB' : (6 * (δZ : ℝ) * (128 * K)) * 2 ^ 10 ≤
      (4 * (ηZ : ℝ) + 4 * δZ + 6 * δZ * Real.exp (2 * C₁)) * 2 ^ 10 * E := by
    have h1 : 6 * (δZ : ℝ) * (128 * K) ≤ 6 * δZ * Real.exp (2 * C₁) :=
      mul_le_mul_of_nonneg_left e2K (by positivity)
    have : (6 * (δZ : ℝ) * (128 * K)) * 2 ^ 10 * 1 ≤
        (4 * (ηZ : ℝ) + 4 * δZ + 6 * δZ * Real.exp (2 * C₁)) * 2 ^ 10 * E := by
      apply mul_le_mul _ e10 (by norm_num) (by positivity)
      nlinarith
    linarith
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  have : 2 * (2 * (ηZ : ℝ)) + 2 * (2 * δZ) + 3 * (2 * δZ) * Real.exp (2 * C₁) =
      4 * (ηZ : ℝ) + 4 * δZ + 6 * δZ * Real.exp (2 * C₁) := by ring
  rw [this]; exact hbase

/-! ### Node quantities as reals -/

theorem Dm_real (d : ℕ) (v : RegNode n) (hm : 1 ≤ v.m) :
    ((FullParams.Dm d v : ℚ) : ℝ) = (FullParams.lam n d : ℝ) * ((v.m : ℝ) - 1) := by
  unfold FullParams.Dm; push_cast [Nat.cast_sub hm]; ring

theorem Dbar_real (d : ℕ) (v : RegNode n) (hm : 1 ≤ v.m) :
    ((FullParams.Dbar d v : ℚ) : ℝ) = (1 - (FullParams.lam n d : ℝ)) * ((v.m : ℝ) - 1) := by
  unfold FullParams.Dbar; push_cast [Nat.cast_sub hm]; ring

theorem ratio_real (d : ℕ) (v : RegNode n) (hm : 1 ≤ v.m) (j : Fin n) :
    ((FullParams.ratio d v j : ℚ) : ℝ) = (v.resDeg d j : ℝ) / ((FullParams.lam n d : ℝ) * ((v.m : ℝ) - 1)) := by
  unfold FullParams.ratio; push_cast; rw [Dm_real d v hm]

theorem coratio_real (d : ℕ) (v : RegNode n) (hm : 1 ≤ v.m) (j : Fin n) :
    ((FullParams.coratio d v j : ℚ) : ℝ) =
      (((v.m : ℝ) - 1) - v.resDeg d j) / ((1 - (FullParams.lam n d : ℝ)) * ((v.m : ℝ) - 1)) := by
  unfold FullParams.coratio; push_cast [Nat.cast_sub hm]; rw [Dbar_real d v hm]

theorem z2_false_of_formula (Θ : FullParams) (d : ℕ) {v : RegNode n} (h : (Θ.nodeType d v).isFormula = true) :
    ((FullParams.deviants d v Θ.ηZ 0).card : ℚ) < Θ.δZ * v.m := by
  unfold FullParams.nodeType at h
  by_cases hb : v.m ≤ Θ.m0 n
  · simp [hb, NodeType.isFormula] at h
  · simp only [hb, ↓reduceIte] at h
    by_cases hz : Θ.z2 d v = true
    · simp only [hz, or_true, ↓reduceIte] at h; split_ifs at h <;> simp [NodeType.isFormula] at h
    · unfold FullParams.z2 at hz; simpa using hz

/-- The bulk of a node: residual vertices within `η_Z D` of `D`. -/
def bulk (Θ : FullParams) (d : ℕ) (v : RegNode n) : Finset (Fin n) :=
  v.residual.filter fun j => |(v.resDeg d j : ℚ) - FullParams.Dm d v| ≤ Θ.ηZ * FullParams.Dm d v

theorem card_bulk_add (Θ : FullParams) (d : ℕ) (v : RegNode n) :
    (bulk Θ d v).card + (FullParams.deviants d v Θ.ηZ 0).card = v.m := by
  classical
  have h := card_filter_add_card_filter_not (s := v.residual)
    (fun j => |(v.resDeg d j : ℚ) - FullParams.Dm d v| ≤ Θ.ηZ * FullParams.Dm d v)
  have e : (v.residual.filter fun j => ¬ |(v.resDeg d j : ℚ) - FullParams.Dm d v| ≤ Θ.ηZ * FullParams.Dm d v) =
      FullParams.deviants d v Θ.ηZ 0 := by
    unfold FullParams.deviants; refine filter_congr fun j _ => ?_; rw [not_le, sub_zero]
  rw [e] at h; exact h

/-- **V.3 (i), formula validity.** A formula node with `m ≥ 64/ε + 2` and `6Bm^{1/8}` above the thresholds of the
child steps satisfies II.1 with `(σ, B, C) = (1/8, B, 2C₁ + 2)`, and so does each of its children. -/
theorem formula_IIone (Θ : FullParams) (hD : FullParams.Design Θ.ε Θ.K Θ.ηZ Θ.δZ Θ.B)
    {d : ℕ} (h2 : 2 * d ≤ n - 1) (hnd : Even (n * d)) {v : RegNode n} (hv : v.Consistent d)
    (hform : (Θ.nodeType d v).isFormula = true) (hm : 64 / (Θ.ε : ℝ) + 2 ≤ v.m)
    (hX : 2 / (Θ.ηZ : ℝ) + 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 ≤ 6 * (Θ.B : ℝ) * (v.m : ℝ) ^ ((1 : ℝ) / 8)) :
    IM.IIone (1 / 8) Θ.B (2 * FullParams.tameC1 Θ.ε Θ.K + 2) (FullParams.resSeq d v) ∧
    ∀ h : v.residual.Nonempty, ∀ S ∈ v.nbhds d (RegNode.exposed (Θ.rule d) v h),
      IM.IIone (1 / 8) Θ.B (2 * FullParams.tameC1 Θ.ε Θ.K + 2)
        (FullParams.resSeq d (v.expose (RegNode.exposed (Θ.rule d) v h) S)) := by
  classical
  obtain ⟨hηT, hδK, hζ⟩ := design_facts hD
  rw [← tameC1_eq Θ.ε Θ.K hD.ε_pos]
  have hε : (0 : ℝ) < Θ.ε := by exact_mod_cast hD.ε_pos
  have hε8 : (Θ.ε : ℝ) ≤ 1 / 8 := by
    have h := (Rat.cast_le (K := ℝ)).2 hD.ε_le; push_cast at h; exact h
  have hK : (2 : ℝ) ≤ Θ.K := by exact_mod_cast hD.K_ge
  have hη0 : (0 : ℝ) < Θ.ηZ := by exact_mod_cast hD.ηZ_pos
  have hδ0 : (0 : ℝ) < Θ.δZ := by exact_mod_cast hD.δZ_pos
  have hδT : 2 * (Θ.δZ : ℝ) ≤ (Θ.ε : ℝ) / 4 / 8 := by
    have h := (Rat.cast_le (K := ℝ)).2 hD.δT_le; push_cast at h; linarith
  have hB0 : (0 : ℝ) < Θ.B := by exact_mod_cast hD.B_pos
  obtain ⟨-, hpow⟩ := Rare.formula_facts Θ d hform
  have h64 : (512 : ℝ) ≤ 64 / (Θ.ε : ℝ) := by rw [le_div_iff₀ hε]; linarith
  have hmr8 : (514 : ℝ) ≤ (v.m : ℝ) := by linarith
  have hm1 : 1 ≤ v.m := by exact_mod_cast (show (1 : ℝ) ≤ v.m by linarith)
  have hm7 : 7 ≤ v.m := by exact_mod_cast (show (7 : ℝ) ≤ v.m by linarith)
  obtain ⟨hlq0, hlq⟩ := FullParams.lam_bounds h2
  have hl12 : (FullParams.lam n d : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).2 hlq; push_cast at h; exact h
  have hl00 : (0 : ℝ) ≤ (FullParams.lam n d : ℝ) := by exact_mod_cast hlq0
  have hdev := z2_false_of_formula Θ d hform
  have hdevr : ((FullParams.deviants d v Θ.ηZ 0).card : ℝ) < Θ.δZ * (v.m : ℝ) := by exact_mod_cast hdev
  have hcb := card_bulk_add Θ d v
  have hcbr : ((bulk Θ d v).card : ℝ) + (FullParams.deviants d v Θ.ηZ 0).card = (v.m : ℝ) := by
    exact_mod_cast hcb
  have hpowr : (6 * (Θ.B : ℝ)) ^ 8 * (v.m : ℝ) ≤ ((FullParams.Dm d v : ℚ) : ℝ) ^ 8 := by exact_mod_cast hpow
  set mr := (v.m : ℝ) with hmr
  set l := (FullParams.lam n d : ℝ) with hl
  set D := l * (mr - 1) with hDdef
  have hDq : ((FullParams.Dm d v : ℚ) : ℝ) = D := Dm_real d v hm1
  have hD6 : 6 * (Θ.B : ℝ) * mr ^ ((1 : ℝ) / 8) ≤ D := by
    refine Rare.eighth_of_pow hB0.le (mul_nonneg hl00 (by linarith)) ?_
    rw [← hDq]; exact hpowr
  have hXpos : 0 ≤ 2 / (Θ.ηZ : ℝ) + 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε := by positivity
  have hDX : 2 / (Θ.ηZ : ℝ) + 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 ≤ D := hX.trans hD6
  have hl0 : 0 < l := by
    rcases hl00.lt_or_eq with h | h
    · exact h
    · exfalso; rw [hDdef, ← h, zero_mul] at hDX; linarith
  have hmpow : mr ^ ((1 : ℝ) / 8) ≤ mr := by
    calc mr ^ ((1 : ℝ) / 8) ≤ mr ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = mr := Real.rpow_one mr
  -- the bulk and the deviants
  have hδm : 0 ≤ (Θ.δZ : ℝ) * mr := by positivity
  have hbulk_card : (1 - 2 * (Θ.δZ : ℝ)) * mr ≤ (bulk Θ d v).card := by
    have e : (1 - 2 * (Θ.δZ : ℝ)) * mr = mr - 2 * ((Θ.δZ : ℝ) * mr) := by ring
    rw [e]; linarith
  have hbulk_mem : ∀ j ∈ bulk Θ d v, j ∈ v.residual ∧ |(v.resDeg d j : ℝ) - D| ≤ Θ.ηZ * D := by
    intro j hj
    simp only [bulk, mem_filter] at hj
    refine ⟨hj.1, ?_⟩
    have h := (Rat.cast_le (K := ℝ)).2 hj.2
    push_cast at h; rw [hDq] at h; exact h
  have hns : ∀ j ∈ v.residual, Θ.ε / 2 ≤ FullParams.ratio d v j ∧ FullParams.ratio d v j ≤ 2 * Θ.K ∧
      Θ.ε / 2 ≤ FullParams.coratio d v j := fun j hj =>
    Θ.nonsevere_facts (Θ.severe_false_of_formula hform hj)
  have hns_r : ∀ j ∈ v.residual, (Θ.ε : ℝ) / 2 ≤ (FullParams.ratio d v j : ℝ) ∧
      (FullParams.ratio d v j : ℝ) ≤ 2 * Θ.K ∧ (Θ.ε : ℝ) / 2 ≤ (FullParams.coratio d v j : ℝ) := fun j hj => by
    obtain ⟨a, b, c⟩ := hns j hj
    refine ⟨?_, ?_, ?_⟩
    · have h := (Rat.cast_le (K := ℝ)).2 a; push_cast at h; exact h
    · have h := (Rat.cast_le (K := ℝ)).2 b; push_cast at h; exact h
    · have h := (Rat.cast_le (K := ℝ)).2 c; push_cast at h; exact h
  have hmB : ∀ k : ℝ, 6 ≤ k → mr - 1 ≤ k → k ≤ mr → (Θ.B : ℝ) * k ^ ((1 : ℝ) / 8 - 1) ≤ l / 4 := by
    intro k hk6 hk1 hkm
    have hk0 : 0 < k := by linarith
    rw [Real.rpow_sub hk0, Real.rpow_one]
    have h1 : k ^ ((1 : ℝ) / 8) ≤ mr ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow hk0.le hkm (by norm_num)
    have hB4 : 4 * (Θ.B : ℝ) * k ^ ((1 : ℝ) / 8) ≤ 6 * (Θ.B : ℝ) * mr ^ ((1 : ℝ) / 8) := by
      have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * Θ.B by positivity)
      have h4 : 0 ≤ (Θ.B : ℝ) * mr ^ ((1 : ℝ) / 8) := by positivity
      have e1 : 4 * (Θ.B : ℝ) * k ^ ((1 : ℝ) / 8) = 4 * Θ.B * (k ^ ((1 : ℝ) / 8)) := rfl
      have e2 : 6 * (Θ.B : ℝ) * mr ^ ((1 : ℝ) / 8) = 4 * Θ.B * mr ^ ((1 : ℝ) / 8) + 2 * ((Θ.B : ℝ) * mr ^ ((1 : ℝ) / 8)) := by
        ring
      linarith
    have hlk : D ≤ l * k := by
      rw [hDdef]; exact mul_le_mul_of_nonneg_left hk1 hl00
    have h2 : 4 * (Θ.B : ℝ) * k ^ ((1 : ℝ) / 8) ≤ l * k := by linarith
    rw [mul_div_assoc', div_le_div_iff₀ hk0 (by norm_num)]
    have e : (Θ.B : ℝ) * k ^ ((1 : ℝ) / 8) * 4 = 4 * Θ.B * k ^ ((1 : ℝ) / 8) := by ring
    rw [e]; exact h2
  have hm'_of : ∀ k : ℝ, 64 / (Θ.ε : ℝ) ≤ k → 1 / k ≤ (Θ.ε : ℝ) / 4 / 16 := by
    intro k hk
    have hk0 : 0 < k := by linarith
    rw [div_le_iff₀ hk0]
    have h1 : 64 ≤ (Θ.ε : ℝ) * k := by rw [div_le_iff₀ hε] at hk; linarith
    have e : (Θ.ε : ℝ) / 4 / 16 * k = (Θ.ε * k) / 64 := by ring
    rw [e]; linarith
  refine ⟨?_, fun h S hS => ?_⟩
  · -- the node itself
    refine band_IIone d v l (Θ.ε / 4) (4 * Θ.K) (2 * Θ.ηZ) (2 * Θ.δZ) Θ.B (1 / 8) (bulk Θ d v) (by omega) hl0 hl12
      (by positivity) (by linarith) (by linarith) (filter_subset _ _) hbulk_card
      (fun j hj => by
        have h := (hbulk_mem j hj).2
        have hD0 : 0 ≤ D := by linarith
        have : (Θ.ηZ : ℝ) * D ≤ 2 * Θ.ηZ * D := mul_le_mul_of_nonneg_right (by linarith) hD0
        linarith)
      (fun j hj hjB => by
        obtain ⟨a, b, c⟩ := hns_r j hj
        rw [ratio_real d v hm1] at a b; rw [coratio_real d v hm1] at c
        exact ⟨by linarith, by linarith, by linarith⟩)
      (by positivity) hδT (by positivity) hηT
      (hm'_of (mr) (by linarith))
      hδK hζ (hmB mr (by linarith) (by linarith) le_rfl) (RowDom.even_resSum hv hnd)
  · -- a child
    set u := RegNode.exposed (Θ.rule d) v h with hu
    have huv := RegNode.exposed_mem (Θ.rule d) v h
    set c := v.expose u S with hc
    have hcch : c ∈ (Θ.tree n d).children v := Θ.expose_mem_children d v h S hS
    have hcv : c.Consistent d := RegNode.consistent_child d (Θ.rule d) v hv c hcch
    have hcres : c.residual = v.residual.erase u := RegNode.residual_expose huv
    have hcm : c.m = v.m - 1 := RegNode.m_expose huv
    have hcmr : (c.m : ℝ) = mr - 1 := by rw [hcm, Nat.cast_sub hm1, Nat.cast_one]
    have hcm1 : 1 ≤ c.m := by omega
    have hDc : ((FullParams.Dm d c : ℚ) : ℝ) = D - l := by rw [Dm_real d c hcm1, hcmr, hDdef]; ring
    have hDcpos : 0 < FullParams.Dm d c := by
      have : (0 : ℝ) < ((FullParams.Dm d c : ℚ) : ℝ) := by rw [hDc]; linarith
      exact_mod_cast this
    have hSc : S ⊆ v.cands d u := (mem_powersetCard.1 hS).1
    have hcK : (2 + 4 * (Θ.K : ℝ)) / (D - l) ≤ Θ.ε / 4 := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 / 2 ≤ D - l := by
        have : 0 ≤ 2 / (Θ.ηZ : ℝ) := by positivity
        linarith
      have h2 : 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε * (Θ.ε / 4) = 2 + 4 * Θ.K := by field_simp
      have h3 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ Θ.ε / 4 by positivity)
      have e : (4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 / 2) * (Θ.ε / 4) =
          4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε * (Θ.ε / 4) + Θ.ε / 8 := by ring
      rw [e, h2] at h3
      have e2 : (D - l) * (Θ.ε / 4) = Θ.ε / 4 * (D - l) := by ring
      linarith
    refine band_IIone d c l (Θ.ε / 4) (4 * Θ.K) (2 * Θ.ηZ) (2 * Θ.δZ) Θ.B (1 / 8) ((bulk Θ d v).erase u)
      (by omega) hl0 hl12 (by positivity) (by linarith) (by linarith)
      (fun j hj => by
        rw [hcres]; exact mem_erase.2 ⟨(mem_erase.1 hj).1, (hbulk_mem j (mem_erase.1 hj).2).1⟩)
      ?_ ?_ ?_ (by positivity) hδT (by positivity) hηT ?_ hδK hζ ?_ (RowDom.even_resSum hcv hnd)
    · -- card
      have h1 := card_sub_one_le_card_erase (s := bulk Θ d v) (a := u)
      have h2 : ((bulk Θ d v).card : ℝ) - 1 ≤ (((bulk Θ d v).erase u).card : ℝ) := by
        have : (bulk Θ d v).card - 1 ≤ ((bulk Θ d v).erase u).card := h1
        have h3 : ((bulk Θ d v).card - 1 : ℝ) ≤ (((bulk Θ d v).card - 1 : ℕ) : ℝ) := by
          rcases Nat.eq_zero_or_pos (bulk Θ d v).card with h0 | h0
          · rw [h0]; simp
          · rw [Nat.cast_sub h0]; simp
        exact h3.trans (by exact_mod_cast this)
      rw [hcmr]
      have e : (1 - 2 * (Θ.δZ : ℝ)) * (mr - 1) = mr - 2 * ((Θ.δZ : ℝ) * mr) - 1 + 2 * Θ.δZ := by ring
      rw [e]
      have h5 : (Θ.δZ : ℝ) * 2 ≤ (Θ.δZ : ℝ) * mr := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      linarith
    · -- bulk
      intro j hj
      obtain ⟨hju, hjB⟩ := mem_erase.1 hj
      obtain ⟨hjr, hjD⟩ := hbulk_mem j hjB
      have hy := RegNode.resDeg_expose (d := d) huv hjr hju hSc
      have hy' : (c.resDeg d j : ℝ) = v.resDeg d j - if j ∈ S then 1 else 0 := by
        have := congrArg (Rat.cast (K := ℝ)) hy
        split_ifs at this ⊢ with hjS <;> push_cast at this <;> exact this
      rw [hy', hcmr]
      have hs : (0 : ℝ) ≤ (if j ∈ S then 1 else 0) ∧ (if j ∈ S then (1 : ℝ) else 0) ≤ 1 := by
        split_ifs <;> norm_num
      have h2D : 2 ≤ (Θ.ηZ : ℝ) * D := by
        have h1 : 2 / (Θ.ηZ : ℝ) ≤ D := by
          have : 0 ≤ 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε := by positivity
          linarith
        rw [div_le_iff₀ hη0] at h1; linarith
      rw [abs_le] at hjD ⊢
      have hηl : (Θ.ηZ : ℝ) * l ≤ 1 / 4 := by
        have h1 : (Θ.ηZ : ℝ) ≤ 1 / 2 := by linarith
        have := mul_le_mul h1 hl12 hl00 (by norm_num)
        linarith
      have e : 2 * (Θ.ηZ : ℝ) * (l * (mr - 1 - 1)) = 2 * (Θ.ηZ * D) - 2 * (Θ.ηZ * l) := by rw [hDdef]; ring
      rw [e]
      constructor <;> linarith [hs.1, hs.2]
    · -- outliers
      intro j hj hjB
      have hj' : j ∈ v.residual.erase u := by rw [← hcres]; exact hj
      obtain ⟨hju, hjr⟩ := mem_erase.1 hj'
      have hjnB : j ∉ bulk Θ d v := fun hb => hjB (mem_erase.2 ⟨hju, hb⟩)
      obtain ⟨-, -, hr, hcr⟩ := Θ.step_bounds hD.ε_pos h2 hform hcch hDcpos hj
      have hr' : |(FullParams.ratio d c j : ℝ) - FullParams.ratio d v j| ≤ (2 + 4 * (Θ.K : ℝ)) / (D - l) := by
        rw [← hDc]; exact_mod_cast hr
      have hcr' : |(FullParams.coratio d c j : ℝ) - FullParams.coratio d v j| ≤
          (2 + 4 * (Θ.K : ℝ)) / (D - l) := by
        rw [← hDc]; exact_mod_cast hcr
      obtain ⟨a, b, cc⟩ := hns_r j hjr
      rw [abs_le] at hr' hcr'
      have a' : (Θ.ε : ℝ) / 4 ≤ (FullParams.ratio d c j : ℝ) := by linarith
      have b' : (FullParams.ratio d c j : ℝ) ≤ 4 * Θ.K := by linarith
      have c' : (Θ.ε : ℝ) / 4 ≤ (FullParams.coratio d c j : ℝ) := by linarith
      rw [ratio_real d c hcm1] at a' b'; rw [coratio_real d c hcm1] at c'
      exact ⟨a', b', c'⟩
    · rw [hcmr]; exact hm'_of (mr - 1) (by linarith)
    · rw [hcmr]; exact hmB (mr - 1) (by linarith) le_rfl (by linarith)

end FormulaNode

end RegularSampling
