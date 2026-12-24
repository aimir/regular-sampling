/-
  The arithmetic of [IM] Theorem `genbox` (§3; Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731) for the
  general exponent `R̃` of `GenR.lean`, on a box `ρ/3 ≤ −lo_j, hi_j ≤ 2ρ` (so `|x_j| ≤ 2ρ`, `|θ_j| ≤ X = 2Kρ`, sides
  `≤ 4ρ`), with `ρ = Λ^{−1/2} m^{−1/2+ε}`, `Λ ≥ B m^{σ−1}`, `|ℓ_j| ρ, (row sums of |γ|) ρ ≤ A₀ m^{−σ/2+ε}` and
  `|c_k(μ_q)| ≤ c_C Λ`:
  * `gen_alpha_arith`: (alphaneed) with `α = m^{−σ/2+4ε}`, `s = r₁` (notes/im_explicit.md, Lemma AD);
  * `gen_trunc_arith`: `M = R_max + Δ_{ℓ₁} + 1 ≤ m` and `Δ_{ℓ₁} M^{r₁−1} ≤ m^{−p}` ([IM] Lemma `truncatedsum`).
-/
import RegularSampling.Analysis.IMProof.GenBoxBase

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory DaughterAux

variable {m : ℕ}

/-- `ρ = Λ^{−1/2} m^{−1/2+ε}` ([IM] (rhodef)). -/
noncomputable def rhoL (Λ : ℝ) (m : ℕ) (ε : ℝ) : ℝ := Λ ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-(1 : ℝ) / 2 + ε)

theorem rho_eq_rhoL (G : Host m) (y : Fin m → ℕ) (ε : ℝ) : rho G y ε = rhoL (bigLambda G y) m ε := rfl

/-- Facts about `ρ` from `B m^{σ−1} ≤ Λ ≤ 1`. -/
theorem rhoL_facts {σ B Λ ε : ℝ} (hB : 0 < B) (hm : 0 < m) (hΛ : B * (m : ℝ) ^ (σ - 1) ≤ Λ) (hΛ1 : Λ ≤ 1) :
    0 < Λ ∧ 0 < rhoL Λ m ε ∧ rhoL Λ m ε ≤ B ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-σ / 2 + ε) ∧
      (m : ℝ) ^ (-(1 : ℝ) / 2 + ε) ≤ rhoL Λ m ε ∧ Λ * m * rhoL Λ m ε ^ 2 = (m : ℝ) ^ (2 * ε) := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < B * (m : ℝ) ^ (σ - 1) := mul_pos hB (Real.rpow_pos_of_pos hmr _)
  have hΛ0 : 0 < Λ := lt_of_lt_of_le hpos hΛ
  refine ⟨hΛ0, mul_pos (Real.rpow_pos_of_pos hΛ0 _) (Real.rpow_pos_of_pos hmr _), ?_, ?_, ?_⟩
  · have h1 : Λ ^ (-(1 : ℝ) / 2) ≤ (B * (m : ℝ) ^ (σ - 1)) ^ (-(1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_nonpos hpos hΛ (by norm_num)
    rw [Real.mul_rpow hB.le (Real.rpow_nonneg hmr.le _), ← Real.rpow_mul hmr.le] at h1
    unfold rhoL
    calc Λ ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-(1 : ℝ) / 2 + ε)
        ≤ B ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ ((σ - 1) * (-(1 : ℝ) / 2)) * (m : ℝ) ^ (-(1 : ℝ) / 2 + ε) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hmr.le _)
      _ = B ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-σ / 2 + ε) := by
          rw [mul_assoc, ← Real.rpow_add hmr]; congr 2; ring
  · have h1 : 1 ≤ Λ ^ (-(1 : ℝ) / 2) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hΛ0 hΛ1 (by norm_num)
    unfold rhoL
    exact le_mul_of_one_le_left (Real.rpow_nonneg hmr.le _) h1
  · have a1 : (Λ ^ (-(1 : ℝ) / 2)) ^ 2 = Λ⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ0.le, ← Real.rpow_neg_one]; norm_num
    have a2 : ((m : ℝ) ^ (-(1 : ℝ) / 2 + ε)) ^ 2 = (m : ℝ) ^ (-1 + 2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hmr.le]; congr 1; push_cast; ring
    have e : (m : ℝ) * (m : ℝ) ^ (-1 + 2 * ε) = (m : ℝ) ^ (2 * ε) := by
      rw [mul_comm, ← Real.rpow_add_one hmr.ne']; congr 1; ring
    unfold rhoL
    rw [mul_pow, a1, a2, ← e]
    field_simp

/-- The weight sum of the (alphaneed) condition for a `Δ̂` supported at `t = 2`. -/
theorem alpha_sum_two {n u : ℕ} (hu : 1 ≤ u) {α c : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 100) (hc : 0 ≤ c) :
    ∑ t ∈ Icc u n, ((t - 1).choose (u - 1) : ℝ) * Real.exp (3 * α * t / 2) * 2 ^ u * (if t = 2 then c else 0) ≤
      144 * c := by
  have hle : ∀ t ∈ Icc u n, ((t - 1).choose (u - 1) : ℝ) * Real.exp (3 * α * t / 2) * 2 ^ u *
      (if t = 2 then c else 0) ≤ if t = 2 then 144 * c else 0 := fun t ht => by
    split_ifs with h2
    · subst h2
      have hut : u ≤ 2 := (mem_Icc.mp ht).1
      have h1 : ((2 - 1).choose (u - 1) : ℝ) ≤ 2 := by
        have := Nat.choose_le_two_pow (2 - 1) (u - 1)
        calc ((2 - 1).choose (u - 1) : ℝ) ≤ 2 ^ (2 - 1) := by exact_mod_cast this
          _ = 2 := by norm_num
      have h2 : Real.exp (3 * α * (2 : ℕ) / 2) ≤ 3 := by
        refine (Real.exp_le_exp.mpr (show 3 * α * ((2 : ℕ) : ℝ) / 2 ≤ 1 by push_cast; linarith)).trans ?_
        have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
      have h3 : (2 : ℝ) ^ u ≤ 4 := by
        calc (2 : ℝ) ^ u ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) hut
          _ = 4 := by norm_num
      have : ((2 - 1).choose (u - 1) : ℝ) * Real.exp (3 * α * (2 : ℕ) / 2) * 2 ^ u ≤ 2 * 3 * 4 := by gcongr
      nlinarith
    · simp
  refine (sum_le_sum hle).trans ?_
  rw [sum_ite_eq']
  split_ifs <;> linarith

/-- `(1 + κ)^m = 1 + O(m^{−p})` when `|κ| ≤ e^{(100α)^{r₁+1}} − 1`, `α = m^{−σ/2+4ε}`. -/
theorem one_add_pow_bound (p : ℕ) {σ : ℝ} (hσ0 : 0 < σ) {ε : ℝ} (hε32 : ε ≤ σ / 32) :
    ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ κ : ℂ, ‖κ‖ ≤ Real.exp ((100 * (m : ℝ) ^ (-σ / 2 + 4 * ε)) ^ (r1 p σ + 1)) - 1 →
      ‖(1 + κ) ^ m - 1‖ ≤ c * (m : ℝ) ^ (-(p : ℝ)) := by
  set r₁ := r1 p σ with hr₁def
  set D := (100 : ℝ) ^ (r₁ + 1) with hD
  have hDpos : 0 < D := by positivity
  obtain ⟨m₄, hm₄⟩ := eventually_rpow_le (a := 1 - 3 / 2 * ((p : ℝ) + 1))
    (by nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]) (by positivity : (0 : ℝ) < 1 / (4 * D))
  refine ⟨max m₄ 1, 4 * D, fun m hm => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  set α := (m : ℝ) ^ (-σ / 2 + 4 * ε) with hαdef
  intro κ hκ
  have hr₁ : (4 * ((p : ℝ) + 1) / σ) - 1 < (r₁ : ℝ) := by
    have := Nat.lt_floor_add_one (4 * ((p : ℝ) + 1) / σ); rw [hr₁def]; unfold r1; linarith
  have hαle : α ≤ (m : ℝ) ^ (-(3 * σ / 8)) := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  set x := (100 * α) ^ (r₁ + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hxle : x ≤ D * (m : ℝ) ^ (-(3 / 2 * ((p : ℝ) + 1))) := by
    have h1 : x ≤ (100 * (m : ℝ) ^ (-(3 * σ / 8))) ^ (r₁ + 1) := by
      rw [hx]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h2 : (100 * (m : ℝ) ^ (-(3 * σ / 8))) ^ (r₁ + 1) = D * (m : ℝ) ^ (-(3 * σ / 8) * ((r₁ : ℝ) + 1)) := by
      rw [mul_pow, hD, ← Real.rpow_natCast ((m : ℝ) ^ (-(3 * σ / 8))), ← Real.rpow_mul hmr.le]; push_cast; rfl
    have h3 : -(3 * σ / 8) * ((r₁ : ℝ) + 1) ≤ -(3 / 2 * ((p : ℝ) + 1)) := by
      have : 4 * ((p : ℝ) + 1) / σ ≤ (r₁ : ℝ) + 1 := by linarith
      have h4 : 3 * σ / 8 * (4 * ((p : ℝ) + 1) / σ) = 3 / 2 * ((p : ℝ) + 1) := by field_simp; ring
      have h5 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 3 * σ / 8)
      rw [h4] at h5
      linarith
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 h3) hDpos.le)
  have h4 := hm₄ m (by omega)
  have hmx : (m : ℝ) * x ≤ 1 / 4 := by
    have e : (m : ℝ) * (m : ℝ) ^ (-(3 / 2 * ((p : ℝ) + 1))) = (m : ℝ) ^ (1 - 3 / 2 * ((p : ℝ) + 1)) := by
      rw [mul_comm, ← Real.rpow_add_one hmr.ne']; congr 1; ring
    calc (m : ℝ) * x ≤ m * (D * (m : ℝ) ^ (-(3 / 2 * ((p : ℝ) + 1)))) := mul_le_mul_of_nonneg_left hxle hmr.le
      _ = D * (m : ℝ) ^ (1 - 3 / 2 * ((p : ℝ) + 1)) := by rw [← e]; ring
      _ ≤ D * (1 / (4 * D)) := mul_le_mul_of_nonneg_left h4 hDpos.le
      _ = 1 / 4 := by field_simp
  have hx1 : x ≤ 1 := by
    have : x ≤ (m : ℝ) * x := le_mul_of_one_le_left hx0 hm1
    linarith
  have hκx : ‖κ‖ ≤ 2 * x := by
    have h := Real.abs_exp_sub_one_le (x := x) (by rw [abs_of_nonneg hx0]; exact hx1)
    rw [abs_of_nonneg hx0] at h
    exact hκ.trans ((le_abs_self _).trans h)
  have hmκ : (m : ℝ) * ‖κ‖ ≤ 1 / 2 := by nlinarith [norm_nonneg κ]
  have hpow : (1 + ‖κ‖) ^ m ≤ Real.exp (m * ‖κ‖) := by
    calc (1 + ‖κ‖) ^ m ≤ Real.exp ‖κ‖ ^ m := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖κ‖]) _
      _ = Real.exp (m * ‖κ‖) := (Real.exp_natCast_mul m ‖κ‖).symm
  have hexp := Real.abs_exp_sub_one_le (x := m * ‖κ‖) (by rw [abs_of_nonneg (by positivity)]; linarith)
  have hy0 : 0 ≤ (m : ℝ) * ‖κ‖ := mul_nonneg hmr.le (norm_nonneg κ)
  rw [abs_of_nonneg (by linarith [Real.add_one_le_exp ((m : ℝ) * ‖κ‖)]), abs_of_nonneg hy0] at hexp
  have hfin : (m : ℝ) * x ≤ D * (m : ℝ) ^ (-(p : ℝ)) := by
    have e : (m : ℝ) * (m : ℝ) ^ (-(3 / 2 * ((p : ℝ) + 1))) = (m : ℝ) ^ (1 - 3 / 2 * ((p : ℝ) + 1)) := by
      rw [mul_comm, ← Real.rpow_add_one hmr.ne']; congr 1; ring
    calc (m : ℝ) * x ≤ m * (D * (m : ℝ) ^ (-(3 / 2 * ((p : ℝ) + 1)))) := mul_le_mul_of_nonneg_left hxle hmr.le
      _ = D * (m : ℝ) ^ (1 - 3 / 2 * ((p : ℝ) + 1)) := by rw [← e]; ring
      _ ≤ D * (m : ℝ) ^ (-(p : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1
            (by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)])) hDpos.le
  calc ‖(1 + κ) ^ m - 1‖ ≤ (1 + ‖κ‖) ^ m - 1 := norm_one_add_pow_sub_one_le κ m
    _ ≤ Real.exp (m * ‖κ‖) - 1 := by linarith
    _ ≤ 2 * (m * ‖κ‖) := hexp
    _ ≤ 2 * (m * (2 * x)) := by gcongr
    _ = 4 * ((m : ℝ) * x) := by ring
    _ ≤ 4 * (D * (m : ℝ) ^ (-(p : ℝ))) := by gcongr
    _ = 4 * D * (m : ℝ) ^ (-(p : ℝ)) := by ring

/-- **The check in [IM] Lemma `applydaughter` for `R̃`**: with `w = 4Kρ`, `X = 2Kρ`,
`Δ̂_t = K^{t−1} K (4ρ)^t/(t−1)! · MRG t X` and `α = m^{−σ/2+4ε}`. -/
theorem gen_alpha_arith (p : ℕ) {σ B A₀ cC K : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hA₀ : 0 ≤ A₀)
    (hcC : 0 ≤ cC) (hK : 0 ≤ K) {ε : ℝ} (hε : 0 < ε) (hε32 : ε ≤ σ / 32) :
    ∃ m₀ : ℕ, ∃ c : ℝ, ∀ m ≥ m₀, ∀ Λ aL γL : ℝ, B * (m : ℝ) ^ (σ - 1) ≤ Λ → Λ ≤ 1 → 0 ≤ aL → 0 ≤ γL →
      aL * rhoL Λ m ε ≤ A₀ * (m : ℝ) ^ (-σ / 2 + ε) → γL * rhoL Λ m ε ≤ A₀ * (m : ℝ) ^ (-σ / 2 + ε) →
        4 * K * rhoL Λ m ε ≤ 1 / 192 ∧ r1 p σ ≤ m ∧ 0 ≤ (m : ℝ) ^ (-σ / 2 + 4 * ε) ∧
          (m : ℝ) ^ (-σ / 2 + 4 * ε) ≤ 1 / 100 ∧
          AlphaNeed m (r1 p σ) ((m : ℝ) ^ (-σ / 2 + 4 * ε)) (fun t => K ^ (t - 1) * K * (4 * rhoL Λ m ε) ^ t /
            (t - 1).factorial * MRG m aL γL (cC * Λ) (2 * K * rhoL Λ m ε) t) ∧
          ∀ κ : ℂ, ‖κ‖ ≤ Real.exp ((100 * (m : ℝ) ^ (-σ / 2 + 4 * ε)) ^ (r1 p σ + 1)) - 1 →
            ‖(1 + κ) ^ m - 1‖ ≤ c * (m : ℝ) ^ (-(p : ℝ)) := by
  set B' := B ^ (-(1 : ℝ) / 2) with hB'def
  have hB' : 0 < B' := Real.rpow_pos_of_pos hB _
  obtain ⟨m₁, hm₁⟩ := eventually_rpow_le (a := -σ / 2 + ε) (by linarith)
    (by positivity : (0 : ℝ) < 1 / ((768 * K + 1) * (B' + 1)))
  set C4 := 48 * K * A₀ + 20000 * K ^ 2 * A₀ + 128000000 * K ^ 3 * cC * B' with hC4
  have hC40 : 0 ≤ C4 := by positivity
  obtain ⟨m₂, hm₂⟩ := eventually_rpow_le (a := -σ / 2 + 4 * ε) (by linarith) (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨m₃, hm₃⟩ := exists_rpow_ge hε C4
  set r₁ := r1 p σ with hr₁def
  obtain ⟨m₄, c₄, hpow1⟩ := one_add_pow_bound p hσ0 hε32
  refine ⟨max (max m₁ m₂) (max (max m₃ m₄) (max r₁ 1)), c₄,
    fun m hm Λ aL γL hΛ hΛ1 haL0 hγL0 haL hγL => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
  obtain ⟨hΛ0, hρ, hρB, -, hΛρ⟩ := rhoL_facts (ε := ε) hB hmpos hΛ hΛ1
  set ρ := rhoL Λ m ε with hρdef
  set α := (m : ℝ) ^ (-σ / 2 + 4 * ε) with hαdef
  have hρs : ρ ≤ 1 / (768 * K + 1) := by
    have h := hm₁ m (by omega)
    calc ρ ≤ B' * (m : ℝ) ^ (-σ / 2 + ε) := hρB
      _ ≤ (B' + 1) * (1 / ((768 * K + 1) * (B' + 1))) := by gcongr; linarith
      _ = 1 / (768 * K + 1) := by field_simp
  have hw192 : 4 * K * ρ ≤ 1 / 192 := by
    calc 4 * K * ρ ≤ 4 * K * (1 / (768 * K + 1)) := by gcongr
      _ ≤ 1 / 192 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hρ1 : ρ ≤ 1 := hρs.trans (by rw [div_le_one (by positivity)]; linarith)
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 / 100 := hm₂ m (by omega)
  refine ⟨hw192, by omega, hα0, hα1, ?_, ?_⟩
  · -- (alphaneed)
    intro u hu
    have hu1 : 1 ≤ u := (mem_Icc.mp hu).1
    set w := 4 * K * ρ with hw
    have hw0 : 0 ≤ w := by positivity
    set L := (m : ℝ) * (cC * Λ) with hL
    have hL0 : 0 ≤ L := by positivity
    set a' := aL + 8 * γL * (2 * K * ρ) with ha'
    have ha'0 : 0 ≤ a' := by positivity
    set Dha : ℕ → ℝ := fun t => w ^ t / (t - 1).factorial * ((if t = 1 then a' else 0) + L * 2 ^ (t - 1) * Fser t w)
      with hDha
    have hsplit : ∀ t ∈ Icc u m, K ^ (t - 1) * K * (4 * ρ) ^ t / (t - 1).factorial *
        MRG m aL γL (cC * Λ) (2 * K * ρ) t = Dha t + (if t = 2 then 8 * γL * w ^ 2 else 0) := fun t ht => by
      have ht1 : 1 ≤ t := hu1.trans (mem_Icc.mp ht).1
      have e1 : K ^ (t - 1) * K * (4 * ρ) ^ t = w ^ t := by
        rw [← pow_succ, show t - 1 + 1 = t by omega, hw, ← mul_pow]; ring
      have e2 : 2 * (2 * K * ρ) = w := by rw [hw]; ring
      unfold MRG
      rw [e1, e2, hDha]
      simp only [ha', hL]
      split_ifs with h1 h2 h2
      · omega
      · subst h1; ring
      · subst h2; simp; ring
      · ring
    have hsum : ∑ t ∈ Icc u m, ((t - 1).choose (u - 1) : ℝ) * Real.exp (3 * α * t / 2) * 2 ^ u *
        (K ^ (t - 1) * K * (4 * ρ) ^ t / (t - 1).factorial * MRG m aL γL (cC * Λ) (2 * K * ρ) t) =
        ∑ t ∈ Icc u m, ((t - 1).choose (u - 1) : ℝ) * Real.exp (3 * α * t / 2) * 2 ^ u * Dha t +
        ∑ t ∈ Icc u m, ((t - 1).choose (u - 1) : ℝ) * Real.exp (3 * α * t / 2) * 2 ^ u *
          (if t = 2 then 8 * γL * w ^ 2 else 0) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun t ht => by rw [hsplit t ht, mul_add]
    beta_reduce
    rw [hsum]
    have hA := alpha_sum_le (n := m) hu1 ha'0 hL0 hw0 hw192 hα0 hα1 Dha (fun t _ => rfl)
    have hB2 := alpha_sum_two (n := m) hu1 hα0 hα1 (by positivity : (0 : ℝ) ≤ 8 * γL * w ^ 2)
    -- each term is `O(m^{−σ/2+3ε})`
    have hm2ε : (1 : ℝ) ≤ (m : ℝ) ^ (2 * ε) := Real.one_le_rpow hm1 (by positivity)
    have hmε2 : (m : ℝ) ^ (-σ / 2 + ε) ≤ (m : ℝ) ^ (-σ / 2 + 3 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
    have t1 : 12 * aL * w ≤ 48 * K * A₀ * (m : ℝ) ^ (-σ / 2 + 3 * ε) := by
      have : aL * w = 4 * K * (aL * ρ) := by rw [hw]; ring
      calc 12 * aL * w = 48 * K * (aL * ρ) := by rw [mul_assoc, this]; ring
        _ ≤ 48 * K * (A₀ * (m : ℝ) ^ (-σ / 2 + ε)) := by gcongr
        _ ≤ 48 * K * (A₀ * (m : ℝ) ^ (-σ / 2 + 3 * ε)) := by gcongr
        _ = _ := by ring
    have t2 : 12 * (8 * γL * (2 * K * ρ)) * w + 144 * (8 * γL * w ^ 2) ≤
        20000 * K ^ 2 * A₀ * (m : ℝ) ^ (-σ / 2 + 3 * ε) := by
      have e : 12 * (8 * γL * (2 * K * ρ)) * w + 144 * (8 * γL * w ^ 2) = 19200 * K ^ 2 * ρ * (γL * ρ) := by
        rw [hw]; ring
      rw [e]
      calc 19200 * K ^ 2 * ρ * (γL * ρ) ≤ 19200 * K ^ 2 * 1 * (A₀ * (m : ℝ) ^ (-σ / 2 + ε)) := by gcongr
        _ ≤ 20000 * K ^ 2 * A₀ * (m : ℝ) ^ (-σ / 2 + 3 * ε) := by
            have : 0 ≤ K ^ 2 * A₀ * (m : ℝ) ^ (-σ / 2 + ε) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hmε2 (by positivity : (0 : ℝ) ≤ K ^ 2 * A₀)]
    have t3 : 2000000 * L * w ^ 3 ≤ 128000000 * K ^ 3 * cC * B' * (m : ℝ) ^ (-σ / 2 + 3 * ε) := by
      have e : 2000000 * L * w ^ 3 = 128000000 * K ^ 3 * cC * ((Λ * m * ρ ^ 2) * ρ) := by rw [hL, hw]; ring
      rw [e, hΛρ]
      have h2 : (m : ℝ) ^ (2 * ε) * ρ ≤ B' * (m : ℝ) ^ (-σ / 2 + 3 * ε) := by
        calc (m : ℝ) ^ (2 * ε) * ρ ≤ (m : ℝ) ^ (2 * ε) * (B' * (m : ℝ) ^ (-σ / 2 + ε)) :=
              mul_le_mul_of_nonneg_left hρB (by positivity)
          _ = B' * (m : ℝ) ^ (-σ / 2 + 3 * ε) := by
              rw [mul_left_comm, ← Real.rpow_add hmr]; congr 2; ring
      calc 128000000 * K ^ 3 * cC * ((m : ℝ) ^ (2 * ε) * ρ) ≤ 128000000 * K ^ 3 * cC * (B' * (m : ℝ) ^ (-σ / 2 + 3 * ε)) := by
            gcongr
        _ = _ := by ring
    have h3 : C4 * (m : ℝ) ^ (-σ / 2 + 3 * ε) ≤ α := by
      have := hm₃ m (by omega)
      rw [hαdef, show -σ / 2 + 4 * ε = ε + (-σ / 2 + 3 * ε) by ring, Real.rpow_add hmr ε (-σ / 2 + 3 * ε)]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hsum2 : 12 * a' * w + 2000000 * L * w ^ 3 + 144 * (8 * γL * w ^ 2) ≤ C4 * (m : ℝ) ^ (-σ / 2 + 3 * ε) := by
      rw [ha', hC4]
      nlinarith [t1, t2, t3]
    linarith
  · exact hpow1 m (by omega)

end MainAux

end RegularSampling.IM
