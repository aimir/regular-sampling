/-
  [IM] §4.3 (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731): the remaining scalar facts for
  Corollary `Ibound`.
  * `F_β` is `2π`-periodic in each coordinate, and `wrapPi` reduces a coordinate to `(−π, π]`, shrinking it, and
    keeping it away from `0` if it was away from `0` and at most `π + δ`.
  * The product bound: with `|θ_j| > t` on `J` and `|θ_j| ≤ t/2` off `J`, the edges from `J` to `J^c` give
    `|F_β(θ)| ≤ exp(−(w_lo/2π²)(m − |J| − 3)|J|t²)` (`norm_Fbeta_le_cross`).
  * Gaussian normalizations: `Z_{J^c} ≤ G₁^{m−|J|}` and `Z_cube ≥ G₁^m/2`, `G₁ = ∫e^{−τt²/2} = (2π/τ)^{1/2}`.
-/
import RegularSampling.Analysis.IMProof.TileInt

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix MeasureTheory MainAux MishaAux

variable {m : ℕ}

/-! ### Periodicity and reduction mod `2π` -/

theorem exp_shift (a : ℂ) (n : ℤ) : Complex.exp (a + n * (2 * Real.pi * Complex.I)) = Complex.exp a := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `F_β` is `2π`-periodic in each coordinate. -/
theorem Fbeta_add_int (G : Host m) (y : Fin m → ℕ) (β θ : Fin m → ℝ) (k : Fin m → ℤ) :
    FourierAux.Fbeta G y β (θ + fun j => 2 * Real.pi * k j) = FourierAux.Fbeta G y β θ := by
  have e1 : ∀ p : Fin m × Fin m,
      Complex.exp (Complex.I * (((θ p.1 + 2 * Real.pi * (k p.1 : ℝ) : ℝ) : ℂ) +
        ((θ p.2 + 2 * Real.pi * (k p.2 : ℝ) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((θ p.1 : ℂ) + θ p.2)) := fun p => by
    rw [← exp_shift (Complex.I * ((θ p.1 : ℂ) + θ p.2)) (k p.1 + k p.2)]
    congr 1
    push_cast
    ring
  have hs : ∑ j, (y j : ℂ) * ((θ j + 2 * Real.pi * (k j : ℝ) : ℝ) : ℂ) =
      ∑ j, (y j : ℂ) * θ j + 2 * Real.pi * ((∑ j, (y j : ℤ) * k j : ℤ) : ℂ) := by
    rw [Int.cast_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by push_cast; ring
  have e2 : Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * ((θ j + 2 * Real.pi * (k j : ℝ) : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * θ j)) := by
    rw [hs, ← exp_shift (-(Complex.I * ∑ j, (y j : ℂ) * θ j)) (-(∑ j, (y j : ℤ) * k j))]
    congr 1
    push_cast
    ring
  unfold FourierAux.Fbeta
  simp only [Pi.add_apply, e1, e2]

/-- Reduction to `(−π, π]`. -/
noncomputable def wrapPi (x : ℝ) : ℝ := toIocMod Real.two_pi_pos (-Real.pi) x

theorem wrapPi_mem (x : ℝ) : wrapPi x ∈ Set.Ioc (-Real.pi) Real.pi := by
  have := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) x
  rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at this

theorem abs_wrapPi_le_pi (x : ℝ) : |wrapPi x| ≤ Real.pi := by
  have := wrapPi_mem x; rw [abs_le]; exact ⟨this.1.le, this.2⟩

theorem wrapPi_eq (x : ℝ) : ∃ k : ℤ, x = wrapPi x + 2 * Real.pi * k := by
  refine ⟨toIocDiv Real.two_pi_pos (-Real.pi) x, ?_⟩
  have := self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) x
  unfold wrapPi
  rw [← this, zsmul_eq_mul]
  ring

theorem abs_wrapPi_le (x : ℝ) : |wrapPi x| ≤ |x| := by
  rcases le_or_gt Real.pi |x| with h | h
  · exact (abs_wrapPi_le_pi x).trans h
  · have hx : x ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
      rw [abs_lt] at h; constructor <;> linarith
    have : wrapPi x = x := (toIocMod_eq_self Real.two_pi_pos).2 hx
    rw [this]

/-- A coordinate away from `0` and at most `π + δ` stays away from `0`. -/
theorem lt_abs_wrapPi {x t δ : ℝ} (ht : t < |x|) (hx : |x| ≤ Real.pi + δ) (htδ : t + δ < Real.pi) :
    t < |wrapPi x| := by
  obtain ⟨k, hk⟩ := wrapPi_eq x
  by_cases hk0 : k = 0
  · rw [hk0, Int.cast_zero, mul_zero, add_zero] at hk
    rw [← hk]; exact ht
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have h2 : 2 * Real.pi ≤ |2 * Real.pi * (k : ℝ)| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]; nlinarith [Real.pi_pos]
    have h3 : |2 * Real.pi * (k : ℝ)| ≤ |x| + |wrapPi x| := by
      have : 2 * Real.pi * (k : ℝ) = x - wrapPi x := by linarith
      rw [this]; exact abs_sub _ _
    linarith

/-- The coordinatewise reduction of `z` mod `2π`, and `F_β(z + u) = F_β(wrap z + u)`. -/
theorem Fbeta_wrap (G : Host m) (y : Fin m → ℕ) (β z u : Fin m → ℝ) :
    FourierAux.Fbeta G y β (z + u) = FourierAux.Fbeta G y β ((fun j => wrapPi (z j)) + u) := by
  choose k hk using fun j => wrapPi_eq (z j)
  have : z + u = ((fun j => wrapPi (z j)) + u) + fun j => 2 * Real.pi * (k j : ℝ) := by
    funext j; simp only [Pi.add_apply]; linarith [hk j]
  rw [this, Fbeta_add_int]

theorem wrap_mem_box (z : Fin m → ℝ) : (fun j => wrapPi (z j)) ∈ FourierAux.box := by
  intro j _
  exact ⟨(wrapPi_mem (z j)).1.le, (wrapPi_mem (z j)).2⟩

/-! ### The product bound -/

/-- **The product bound** over the edges from `J` to `J^c`. -/
theorem tile_prod (G : Host m) (hG : G.IsNearComplete 2) (y : Fin m → ℕ) (β θ : Fin m → ℝ)
    (hθ : θ ∈ FourierAux.box) (J : Finset (Fin m)) {wlo t : ℝ} (hwlo0 : 0 ≤ wlo)
    (hw : ∀ j k, wlo ≤ lam β j k * (1 - lam β j k)) (ht0 : 0 ≤ t) (htπ : t ≤ Real.pi)
    (hJ : ∀ j ∈ J, t < |θ j|) (hout : ∀ j, j ∉ J → |θ j| ≤ t / 2) (hm : J.card + 3 ≤ m) :
    ‖FourierAux.Fbeta G y β θ‖ ≤
      Real.exp (-(wlo / (2 * Real.pi ^ 2) * ((m : ℝ) - J.card - 3) * (J.card * t ^ 2))) := by
  classical
  set S := univ.filter fun j => t < |θ j| with hSdef
  have hS : ∀ j, j ∈ S ↔ t < |θ j| := fun j => by simp [hSdef]
  refine (norm_Fbeta_le_cross G hG y β θ S hwlo0 hw ht0 htπ hθ hS).trans ?_
  rw [Real.exp_le_exp, neg_le_neg_iff]
  set U₁ := univ.filter fun j => |θ j| ≤ t / 2 with hU₁
  have hc : 0 ≤ wlo / (2 * Real.pi ^ 2) := by positivity
  have hU : (m : ℝ) - J.card ≤ U₁.card := by
    have hsub : univ \ J ⊆ U₁ := fun j hj => by
      rw [mem_sdiff] at hj
      exact mem_filter.2 ⟨mem_univ _, hout j hj.2⟩
    have h1 := card_le_card hsub
    rw [card_univ_sdiff, Fintype.card_fin] at h1
    have h2 : J.card ≤ m := by omega
    have : ((m - J.card : ℕ) : ℝ) ≤ U₁.card := by exact_mod_cast h1
    rw [Nat.cast_sub h2] at this
    exact this
  have hsum : (J.card : ℝ) * t ^ 2 ≤ ∑ j ∈ S, θ j ^ 2 := by
    have hJS : J ⊆ S := fun j hj => (hS j).2 (hJ j hj)
    calc (J.card : ℝ) * t ^ 2 = ∑ _j ∈ J, t ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ J, θ j ^ 2 := sum_le_sum fun j hj => by
          have := hJ j hj
          rw [← sq_abs (θ j)]
          exact pow_le_pow_left₀ ht0 this.le 2
      _ ≤ ∑ j ∈ S, θ j ^ 2 := sum_le_sum_of_subset_of_nonneg hJS fun _ _ _ => sq_nonneg _
  have hm' : (0 : ℝ) ≤ (m : ℝ) - J.card - 3 := by
    have : ((J.card + 3 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
    push_cast at this; linarith
  have h0 : 0 ≤ (J.card : ℝ) * t ^ 2 := by positivity
  calc wlo / (2 * Real.pi ^ 2) * ((m : ℝ) - J.card - 3) * (J.card * t ^ 2)
      ≤ wlo / (2 * Real.pi ^ 2) * ((U₁.card : ℝ) - 3) * (J.card * t ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc) h0
    _ ≤ wlo / (2 * Real.pi ^ 2) * ((U₁.card : ℝ) - 3) * ∑ j ∈ S, θ j ^ 2 :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hc (by linarith))

/-! ### Gaussian normalizations -/

theorem G1_eq {τ : ℝ} (hτ : 0 < τ) :
    ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) = Real.sqrt (2 * Real.pi / τ) := by
  have h := integral_gaussian (τ / 2)
  have e : Real.pi / (τ / 2) = 2 * Real.pi / τ := by field_simp
  rw [e] at h
  have e2 : (fun t : ℝ => Real.exp (-(τ * t ^ 2) / 2)) = fun t => Real.exp (-(τ / 2) * t ^ 2) := by
    funext t; ring_nf
  rw [e2, h]

theorem gwt_extJ (J : Finset (Fin m)) (τ : ℝ) (b : {j // j ∉ J} → ℝ) :
    gwt τ (extJ J b) = ∏ j, Real.exp (-(τ * b j ^ 2) / 2) := by
  unfold gwt
  rw [← Real.exp_sum]
  congr 1
  have h := Fintype.sum_subtype_add_sum_subtype (fun j : Fin m => j ∉ J) (fun j => extJ J b j ^ 2)
  have h1 : ∑ i : {j // j ∉ J}, extJ J b i.1 ^ 2 = ∑ i, b i ^ 2 :=
    sum_congr rfl fun i _ => by simp only [extJ, dif_neg i.2]
  have h2 : ∑ i : {j // ¬ j ∉ J}, extJ J b i.1 ^ 2 = 0 :=
    sum_eq_zero fun i _ => by simp [extJ, not_not.1 i.2]
  rw [h1, h2, add_zero] at h
  rw [← h, mul_sum, ← sum_neg_distrib, sum_div]

theorem card_compl_subtype (J : Finset (Fin m)) : Fintype.card {j // j ∉ J} = m - J.card := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- `Z_{J^c} ≤ G₁^{m−|J|}`. -/
theorem cubJc_gwt_le {τ : ℝ} (hτ : 0 < τ) (J : Finset (Fin m)) (lo hi : Fin m → ℝ) :
    ∫ b in cubJc J lo hi, gwt τ (extJ J b) ≤ (∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2)) ^ (m - J.card) := by
  have hbox : volume.restrict (cubJc J lo hi) =
      Measure.pi fun j : {j // j ∉ J} => volume.restrict (Set.Icc (lo j) (hi j)) := by
    rw [volume_pi]; exact Measure.restrict_pi_pi _ _
  rw [hbox]
  simp only [gwt_extJ]
  rw [integral_fintype_prod_eq_prod (f := fun _ x => Real.exp (-(τ * x ^ 2) / 2)), ← card_compl_subtype J,
    ← Finset.card_univ, ← prod_const]
  refine prod_le_prod₀ (fun j _ => setIntegral_nonneg measurableSet_Icc fun _ _ => (Real.exp_pos _).le)
    fun j _ => setIntegral_le_integral (integrable_gauss1 hτ) (Filter.Eventually.of_forall fun _ =>
      (Real.exp_pos _).le)

/-- `Z_cube ≥ G₁^m/2` once the tail is small. -/
theorem cube_gwt_ge {τ ρ : ℝ} (hτ : 0 < τ) (hρ : 0 ≤ ρ) (hm : 0 < m)
    (hsm : 4 * m * Real.exp (-(τ * ρ ^ 2) / 2) ≤ 1) :
    (∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2)) ^ m / 2 ≤ ∫ x in cube m ρ, gwt τ x := by
  set G1 := ∫ t : ℝ, Real.exp (-(τ * t ^ 2) / 2) with hG1
  have hG0 : 0 ≤ G1 := integral_nonneg fun _ => (Real.exp_pos _).le
  have hint : Integrable (gwt (m := m) τ) := by
    have := integrable_gwt_exp hτ 0 ⟨0, hm⟩
    simpa using this
  have hfull : ∫ x : Fin m → ℝ, gwt τ x = G1 ^ m := by
    have := integral_gwt_mul_prod (m := m) τ (fun _ _ => 1)
    simp only [prod_const_one, mul_one] at this
    rw [this, prod_const, card_univ, Fintype.card_fin]
  have hsplit := integral_add_compl (MeasurableSet.univ_pi fun _ : Fin m => measurableSet_Icc (a := -ρ) (b := ρ))
    hint
  have htail := gauss_tail_cube (m := m) hτ hρ
  have hcube : cube m ρ = Set.univ.pi fun _ : Fin m => Set.Icc (-ρ) ρ := rfl
  rw [← hcube, hfull] at hsplit
  have hGm : 0 ≤ G1 ^ m := pow_nonneg hG0 _
  have : (m : ℝ) * (2 * Real.exp (-(τ * ρ ^ 2) / 2)) * G1 ^ m ≤ G1 ^ m / 2 := by
    have : (m : ℝ) * (2 * Real.exp (-(τ * ρ ^ 2) / 2)) ≤ 1 / 2 := by linarith
    calc (m : ℝ) * (2 * Real.exp (-(τ * ρ ^ 2) / 2)) * G1 ^ m ≤ 1 / 2 * G1 ^ m :=
          mul_le_mul_of_nonneg_right this hGm
      _ = G1 ^ m / 2 := by ring
  linarith

end IBoundAux

end RegularSampling.IM
