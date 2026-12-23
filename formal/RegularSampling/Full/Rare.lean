/-
  Part IV of full_proof.md (rare events of the exposure process), stated as leaves. Probabilities are for the
  uniform d-regular graph on `Fin n`, written as counts: `cnt n d E ≤ p · |regAdj n d|` means `P(E) ≤ p`.
  * IV.1 HYP: hypergeometric tails of `y_j(k) = e(j, R_k ∖ j)` (`hyp_dev`, `hyp_rate`);
  * IV.3 KFOLD-λ: `k` vertices extreme at once (`kfold`), via RD (`FullParams.rd_step`);
  * IV.4 JOINT-λ: many deviating vertices (`joint`);
  * IV.5 QUEUE: a near-severe vertex forces a queue of out-of-band exposures (deterministic, `queue`);
  * IV.6 ORDER and its corollary (Q), (Z): SAR-FULL's path rarely goes far out of order (`order`), and rarely has a
    near-severe or near-Z2 formula node at stage `m` (`near_rare`). V.5 uses `near_rare`, with the rate `a` chosen
    to beat BASE's `8^{m(e+1)}`.
-/
import RegularSampling.Full.Split
import RegularSampling.Full.Tilt
import RegularSampling.Full.Queue

namespace RegularSampling

namespace Rare

open FullParams

/-! ### Definitions -/

/-- The suffix `R_k`: the `k` vertices with the largest indices. -/
def suffix (n k : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => n - k ≤ (i : ℕ)

/-- `y_j(k) = e(j, R_k ∖ j)` in the graph `A`. -/
def yk {n : ℕ} (A : Fin n → Fin n → Bool) (j : Fin n) (k : ℕ) : ℕ :=
  ((suffix n k).filter fun i => i ≠ j ∧ A j i = true).card

/-- `D_k = λ(k − 1)` and `D̄_k = (1 − λ)(k − 1)` with `λ = d/(n − 1)`. -/
noncomputable def Dk (n d k : ℕ) : ℝ := (lam n d : ℝ) * ((k - 1 : ℕ) : ℝ)
noncomputable def Dbk (n d k : ℕ) : ℝ := (1 - (lam n d : ℝ)) * ((k - 1 : ℕ) : ℝ)

/-- The ratio `r_j(k) = y_j(k)/D_k` and co-ratio `r̄_j(k) = (k − 1 − y_j(k))/D̄_k`. -/
noncomputable def rk {n : ℕ} (d : ℕ) (A : Fin n → Fin n → Bool) (j : Fin n) (k : ℕ) : ℝ := yk A j k / Dk n d k
noncomputable def rbk {n : ℕ} (d : ℕ) (A : Fin n → Fin n → Bool) (j : Fin n) (k : ℕ) : ℝ :=
  (((k - 1 : ℕ) : ℝ) - yk A j k) / Dbk n d k

/-- `j` is `(θ_lo, θ_hi)`-extreme at `k`: `r_j(k) < θ_lo`, `r_j(k) > θ_hi` or `r̄_j(k) < θ_lo`. -/
def Extreme {n : ℕ} (d : ℕ) (θlo θhi : ℝ) (A : Fin n → Fin n → Bool) (j : Fin n) (k : ℕ) : Prop :=
  rk d A j k < θlo ∨ θhi < rk d A j k ∨ rbk d A j k < θlo

/-- `Typ_s`: every `j ∈ R_s` has `|y_j(s) − D_s| ≤ η₁ D_s`. -/
def Typ {n : ℕ} (d : ℕ) (η₁ : ℝ) (s : ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  ∀ j ∈ suffix n s, |(yk A j s : ℝ) - Dk n d s| ≤ η₁ * Dk n d s

open Classical in
/-- The number of d-regular graphs with property `E`. -/
noncomputable def cnt (n d : ℕ) (E : (Fin n → Fin n → Bool) → Prop) : ℕ := ((regAdj n d).filter E).card

/-- The Poisson rate `h(x) = x log x − x + 1`. -/
noncomputable def hRate (x : ℝ) : ℝ := x * Real.log x - x + 1

/-- `v` lies on the path of `A` in SAR-FULL: visitable, and `A` is one of its completions. -/
def OnPath (Θ : FullParams) (n d : ℕ) (A : Fin n → Fin n → Bool) (v : RegNode n) : Prop :=
  Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v ∧ A ∈ v.completions d

/-- The out-of-order set `X = {a, …, n − 1} ∖ R` of a node with residual set `R` and least residual vertex `a`. -/
def outOfOrder {n : ℕ} (v : RegNode n) : Finset (Fin n) :=
  if h : v.residual.Nonempty then (Finset.univ.filter fun i => v.residual.min' h ≤ i) \ v.residual else ∅

/-- `𝒢_m`: every node of the path at stage `≥ m` has `|X| ≤ η₁ D`. -/
def OrderGood (Θ : FullParams) (n d : ℕ) (η₁ : ℝ) (m : ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  ∀ v, OnPath Θ n d A v → m ≤ v.m → ((outOfOrder v).card : ℝ) ≤ η₁ * Dk n d v.m

/-! ### IV.1 HYP -/

/-- **HYP (a).** The neighbourhood of `j` is a uniform `d`-subset, so `y_j(k)` is hypergeometric with mean `D_k`, and
`P(|y_j(k) − D_k| ≥ t D_k) ≤ 2 e^{−t² D_k/3}` for `0 < t ≤ 1` ([Ho]: binomial Chernoff bounds apply). -/
theorem hyp_dev (n d k : ℕ) (hk : k ≤ n) (j : Fin n) (hj : j ∈ suffix n k) (h2 : 2 * d ≤ n - 1) (t : ℝ) (ht0 : 0 < t)
    (ht1 : t ≤ 1) :
    (cnt n d (fun A => t * Dk n d k ≤ |(yk A j k : ℝ) - Dk n d k|) : ℝ) ≤
      2 * Real.exp (-(t ^ 2 * Dk n d k / 3)) * (regAdj n d).card := by
  sorry

/-- **HYP (b).** Poisson-rate tails: `P(r_j(k) ≤ θ) ≤ e^{−D_k h(θ)}` for `θ < 1`, `P(r_j(k) ≥ θ) ≤ e^{−D_k h(θ)}` for
`θ > 1`, and `P(r̄_j(k) ≤ θ) ≤ e^{−D̄_k h(θ)} ≤ e^{−D_k h(θ)}` for `θ < 1` (as `λ ≤ 1/2`). -/
theorem hyp_rate (n d k : ℕ) (hk : k ≤ n) (j : Fin n) (hj : j ∈ suffix n k) (h2 : 2 * d ≤ n - 1) :
    (∀ θ, 0 < θ → θ < 1 →
      (cnt n d (fun A => rk d A j k ≤ θ) : ℝ) ≤ Real.exp (-(Dk n d k * hRate θ)) * (regAdj n d).card) ∧
    (∀ θ, 1 < θ →
      (cnt n d (fun A => θ ≤ rk d A j k) : ℝ) ≤ Real.exp (-(Dk n d k * hRate θ)) * (regAdj n d).card) ∧
    (∀ θ, 0 < θ → θ < 1 →
      (cnt n d (fun A => rbk d A j k ≤ θ) : ℝ) ≤ Real.exp (-(Dk n d k * hRate θ)) * (regAdj n d).card) := by
  sorry

/-! ### IV.3 KFOLD-λ and IV.4 JOINT-λ -/

/-- **KFOLD-λ (IV.3).** For thresholds `0 < θ_lo ≤ 1/2` and `θ_hi ≥ 5/4` there are `h₁ > 0` and `η₁* > 0` such that
for `η₁ ≤ η₁*` (and `m` large, with `D_m ≥ B m^σ`): for `J ⊆ R_s` with `|J| ≤ min(η₁ D_s, D_m/64)` and stages
`k_j ∈ [m, s]` with `j ∈ R_{k_j}`,
`P(Typ_s ∧ every j ∈ J is extreme at k_j) ≤ Π_j 3 C_s e^{−h₁ D_{k_j}}`, `C_s = 2e^{K₃}(4√D_s + 1)`.
(RD along the rows of `J`, then Chernoff for the product law.) -/
theorem kfold (σ B θlo θhi : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hlo0 : 0 < θlo) (hlo : θlo ≤ 1 / 2)
    (hhi : 5 / 4 ≤ θhi) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ η₁s : ℝ, 0 < η₁s ∧ ∀ η₁, 0 < η₁ → η₁ ≤ η₁s → ∃ K₃ : ℝ, ∃ m₀ : ℕ,
      ∀ n d, 2 * d ≤ n - 1 → ∀ m s, m₀ ≤ m → m ≤ s → s ≤ n → B * (m : ℝ) ^ σ ≤ Dk n d m →
        ∀ J : Finset (Fin n), J ⊆ suffix n s → (J.card : ℝ) ≤ η₁ * Dk n d s → (J.card : ℝ) ≤ Dk n d m / 64 →
          ∀ kj : Fin n → ℕ, (∀ j ∈ J, m ≤ kj j ∧ kj j ≤ s ∧ j ∈ suffix n (kj j)) →
            (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j (kj j)) : ℝ) ≤
              (∏ j ∈ J, 3 * (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1)) *
                Real.exp (-(h₁ * Dk n d (kj j)))) * (regAdj n d).card := by
  sorry

/-- **JOINT-λ (IV.4).** For `0 < η ≤ 1` and `δ > 0` there is `η₁* > 0` such that for `η₁ ≤ η₁*` (and `m` large, with
`D_m ≥ B m^σ`), with `k₀ = min(⌈δm/8⌉, ⌊η₁ D_s⌋)`:
`P(Typ_s ∧ ≥ δm/4 vertices of R_m have |y_j(m) − D_m| > ηD_m) ≤ 2 (em/k₀)^{k₀} C_s^{k₀} e^{−k₀ η² D_m/40}`.
(Same-sign reduction, RD, Bernstein.) -/
theorem joint (σ B η δ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hη0 : 0 < η) (hη1 : η ≤ 1) (hδ : 0 < δ) :
    ∃ η₁s : ℝ, 0 < η₁s ∧ ∀ η₁, 0 < η₁ → η₁ ≤ η₁s → ∃ K₃ : ℝ, ∃ m₀ : ℕ,
      ∀ n d, 2 * d ≤ n - 1 → ∀ m s, m₀ ≤ m → m ≤ s → s ≤ n → B * (m : ℝ) ^ σ ≤ Dk n d m →
        (cnt n d (fun A => Typ d η₁ s A ∧
            δ * m / 4 ≤ (((suffix n m).filter fun j => η * Dk n d m < |(yk A j m : ℝ) - Dk n d m|).card : ℝ)) : ℝ) ≤
          2 * (Real.exp 1 * m / (min ⌈δ * m / 8⌉₊ ⌊η₁ * Dk n d s⌋₊ : ℕ)) ^ (min ⌈δ * m / 8⌉₊ ⌊η₁ * Dk n d s⌋₊) *
            (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1)) ^ (min ⌈δ * m / 8⌉₊ ⌊η₁ * Dk n d s⌋₊) *
            Real.exp (-((min ⌈δ * m / 8⌉₊ ⌊η₁ * Dk n d s⌋₊ : ℕ) * η ^ 2 * Dk n d m / 40)) * (regAdj n d).card := by
  sorry

/-! ### IV.5 QUEUE -/

/-- **QUEUE (IV.5).** Let `w` lie above `v` on a SAR-FULL path (every node from `w` down to `v`'s parent is a
formula node), `T′ = w.m − v.m`. If some residual vertex of `v` is near-severe, `D ≥ 12 c_K/ε` at `v` and
`T′ = ⌊(ε/2) D / c_K⌋ − 2` (`c_K = 2 + 4K`), then at `w` at least `T′ + 1` residual vertices are
`(3ε/2, 2K/3)`-extreme: the `T′` vertices exposed in between (each had score `> 1`, so was out of band), and `j`. -/
theorem queue (Θ : FullParams) (hε0 : 0 < Θ.ε) (hε : Θ.ε ≤ 1 / 8) (hK : 2 ≤ Θ.K) (n d : ℕ) (h2 : 2 * d ≤ n - 1)
    (w v : RegNode n) (hwv : Visitable (Θ.tree n d) (Θ.programs n d) w v)
    (j : Fin n) (hj : j ∈ v.residual) (hns : Θ.nearSevere d v j = true)
    (hD : 12 * (2 + 4 * Θ.K) / Θ.ε ≤ Dm d v) (T' : ℕ)
    (hT' : (T' : ℤ) = ⌊Θ.ε / 2 * Dm d v / (2 + 4 * Θ.K)⌋ - 2) (hm : w.m = v.m + T') :
    T' + 1 ≤ (w.residual.filter fun i => ratio d w i < 3 * Θ.ε / 2 ∨ 2 * Θ.K / 3 < ratio d w i ∨
      coratio d w i < 3 * Θ.ε / 2).card := by
  classical
  set δ := (2 + 4 * Θ.K) / Dm d v with hδ
  have hcK : 0 < 2 + 4 * Θ.K := by linarith
  have hD0 : 0 < Dm d v := lt_of_lt_of_le (by positivity) hD
  have hδ0 : 0 < δ := div_pos hcK hD0
  have hT'le : (T' : ℚ) * δ ≤ Θ.ε / 2 - 2 * δ := by
    have h1 : ((T' : ℤ) : ℚ) ≤ Θ.ε / 2 * Dm d v / (2 + 4 * Θ.K) - 2 := by
      rw [hT']; push_cast
      linarith [Int.floor_le (Θ.ε / 2 * Dm d v / (2 + 4 * Θ.K))]
    push_cast at h1
    calc (T' : ℚ) * δ ≤ (Θ.ε / 2 * Dm d v / (2 + 4 * Θ.K) - 2) * δ := mul_le_mul_of_nonneg_right h1 hδ0.le
      _ = Θ.ε / 2 - 2 * δ := by rw [hδ]; field_simp
  obtain ⟨i1, i2, i3, i4⟩ := queue_aux Θ hε0 hε hK h2 v j hj hns hD0 T' hT'le T' le_rfl w hwv hm
  rw [← hδ] at i3 i4
  have hsub : insert j (w.residual \ v.residual) ⊆ w.residual.filter fun i => ratio d w i < 3 * Θ.ε / 2 ∨
      2 * Θ.K / 3 < ratio d w i ∨ coratio d w i < 3 * Θ.ε / 2 := by
    intro y hy
    rw [Finset.mem_insert] at hy
    rw [Finset.mem_filter]
    rcases hy with rfl | hy
    · refine ⟨i1 hj, ?_⟩
      obtain ⟨r1, r2⟩ := i3 y hj
      rw [abs_le] at r1 r2
      have hns' := hns
      unfold nearSevere at hns'
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hns'
      rw [← hδ] at hns'
      rcases hns' with (h | h) | h
      · left; linarith
      · right; left; linarith
      · right; right; linarith
    · refine ⟨(Finset.mem_sdiff.1 hy).1, ?_⟩
      rcases i4 y hy with h | h | h
      · left; linarith
      · right; left; linarith
      · right; right; linarith
  have hjn : j ∉ w.residual \ v.residual := fun h => (Finset.mem_sdiff.1 h).2 hj
  calc T' + 1 = (insert j (w.residual \ v.residual)).card := by rw [Finset.card_insert_of_notMem hjn, i2]
    _ ≤ _ := Finset.card_le_card hsub

/-! ### IV.6 ORDER and the stage-m bounds -/

/-- **ORDER (IV.6).** For design constants and a rate `a > 0` there is `η₁* > 0` such that for `η₁ ≤ η₁*` there are
`c₁ > 0` and `m₀`: if `m₁ ≥ m₀`, then at every stage `m ≥ m₀` with `m ≥ 3(⌊log₂ n⌋ + 1)` and `D_m ≥ 6B m^{1/8}`,
`P(¬𝒢_m) ≤ e^{−am} + n e^{−c₁ D_m²}`. (First failure, relaxed events at fixed suffixes, KFOLD-λ, HYP (b).) -/
theorem order (ε K ηZ δZ B : ℚ) (hD : Design ε K ηZ δZ B) (a : ℝ) (ha : 0 < a) :
    ∃ η₁s : ℝ, 0 < η₁s ∧ ∀ η₁, 0 < η₁ → η₁ ≤ η₁s → ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ m₀ : ℕ,
      ∀ Θ : FullParams, Θ.ε = ε → Θ.K = K → Θ.ηZ = ηZ → Θ.δZ = δZ → Θ.B = B → m₀ ≤ Θ.m₁ →
        ∀ n d, 2 * d ≤ n - 1 → ∀ m : ℕ, m₀ ≤ m → 3 * (Nat.log 2 n + 1) ≤ m →
          6 * (B : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 8) ≤ Dk n d m →
            (cnt n d (fun A => ¬ OrderGood Θ n d η₁ m A) : ℝ) ≤
              (Real.exp (-(a * m)) + n * Real.exp (-(c₁ * Dk n d m ^ 2))) * (regAdj n d).card := by
  sorry

/-- **(Q) and (Z) (IV.6, corollary).** For design constants and a rate `a > 0` there are `c > 0` and `m₀` such that,
if `m₁ ≥ m₀`, the probability that the path of a uniform d-regular graph has a near-severe or near-Z2 formula node at
stage `m` is at most `(m + 1)² (e^{−am} + n e^{−c D_m²} + e^{−c m D_m})`. (QUEUE and KFOLD-λ for (Q), JOINT-λ for (Z),
both under ORDER's `𝒢_m`.) This is the input of V.5: such nodes, and the fallback nodes below them, are where the
cost can be `8^{m(e+1)}` or `e^{O(D)}`. -/
theorem near_rare (ε K ηZ δZ B : ℚ) (hD : Design ε K ηZ δZ B) (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ,
      ∀ Θ : FullParams, Θ.ε = ε → Θ.K = K → Θ.ηZ = ηZ → Θ.δZ = δZ → Θ.B = B → m₀ ≤ Θ.m₁ →
        ∀ n d, 2 * d ≤ n - 1 → ∀ m : ℕ,
          (cnt n d (fun A => ∃ v, OnPath Θ n d A v ∧ v.m = m ∧ (Θ.nodeType d v).isFormula = true ∧
              ((∃ j ∈ v.residual, Θ.nearSevere d v j = true) ∨ Θ.nearZ2 d v = true)) : ℝ) ≤
            ((m : ℝ) + 1) ^ 2 * (Real.exp (-(a * m)) + n * Real.exp (-(c * Dk n d m ^ 2)) +
              Real.exp (-(c * m * Dk n d m))) * (regAdj n d).card := by
  sorry

end Rare

end RegularSampling
