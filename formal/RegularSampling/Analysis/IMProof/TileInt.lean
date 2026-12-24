/-
  [IM] §4.3 (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731): the tile integral as a truncated
  Gaussian expectation. With `z = Tw` and `x = (0 on J, y off J)`,
    `F_β(T(w + x)) = F_β(z)·exp(R̃(TPx))·e^{−τ|x|²/2}`,
  where `R̃` has the redistributed coefficients (`linR`, `gamR`) and `λ̃ = λ̃(λ, z_j + z_k)`. Integrating over the
  cuboid and adding Gaussian dummies on `J` (`slice_eset`):
    `∫_{cuboid} F_β(T(w + y)) dy = F_β(z)·Z_{J^c}·E exp(R̃(TPX̂))`.
  The base integral `J₀` is the case `J = ∅`, `w = 0` of the same shape: `R = R̃` with `λ̃ = λ` and no `A`, `B`.
-/
import RegularSampling.Analysis.IMProof.TileBounds
import RegularSampling.Analysis.IMProof.TileFub

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix FlCAux MainAux MishaAux MeasureTheory

variable {m : ℕ}

theorem qf_T (Q T : Matrix (Fin m) (Fin m) ℝ) {τ : ℝ}
    (hTQT : T.transpose * Q * T = τ • (1 : Matrix (Fin m) (Fin m) ℝ)) (x : Fin m → ℝ) :
    GaussAux.qf Q (T *ᵥ x) = τ * ∑ j, x j ^ 2 := by
  unfold GaussAux.qf
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, mulVec_mulVec,
    hTQT, smul_mulVec, one_mulVec, smul_dotProduct, smul_eq_mul]
  simp [dotProduct, sq]

/-- The exponent of the tile: `R̃` with redistributed coefficients and `λ̃`. -/
noncomputable def RT (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
    (J : Finset (Fin m)) (z : Fin m → ℝ) (θ : Fin m → ℝ) : ℂ :=
  RG (FourierAux.edges G) (linR G y β z (PiM T J)) (gamR G β z (PiM T J)) (fun q => lamT β z q.1 q.2) θ

/-- **The tile integrand**, at a base point `z` with `F_β(Tw + ·) = F_β(z + ·)` (e.g. `z ≡ Tw` mod `2π`). -/
theorem tile_integrand (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
    (hdet : T.det ≠ 0) {τ : ℝ} (hTQT : T.transpose * Qw G β * T = τ • (1 : Matrix (Fin m) (Fin m) ℝ))
    (J : Finset (Fin m)) (w z x : Fin m → ℝ)
    (hz : ∀ u, FourierAux.Fbeta G y β (T *ᵥ w + u) = FourierAux.Fbeta G y β (z + u)) (hx : Pm J *ᵥ x = x)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (z p.1 + z p.2))
    (hsmall : ∀ p ∈ FourierAux.edges G, |(T *ᵥ x) p.1 + (T *ᵥ x) p.2| ≤ 1) :
    FourierAux.Fbeta G y β (T *ᵥ (w + x)) = FourierAux.Fbeta G y β z *
      (Complex.exp (RT G y β T J z ((T * Pm J) *ᵥ x)) * (gwt τ x : ℂ)) := by
  have hTx : (T * Pm J) *ᵥ x = T *ᵥ x := by rw [← mulVec_mulVec, hx]
  rw [mulVec_add, hz, Fbeta_add G y β z (T *ᵥ x) (fun p hp =>
    denom_ne_zero (lam_mem β p.1 p.2).1.le (lam_mem β p.1 p.2).2.le (hreg p hp))]
  congr 1
  rw [Ftil_eq_exp G y β z (T *ᵥ x) hreg hsmall]
  unfold RT
  rw [RG_redist G y β z (PiM T J) _ _ (PiM_fix hdet J x), hTx, qf_T _ _ hTQT]
  rw [gwt, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  unfold RG pairForm
  push_cast
  ring

theorem Pm_extJ (J : Finset (Fin m)) (b : {j // j ∉ J} → ℝ) : Pm J *ᵥ extJ J b = extJ J b := by
  rw [Pm_mulVec]; funext j; by_cases hj : j ∈ J <;> simp [extJ, hj]

theorem RT_Pm (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
    (J : Finset (Fin m)) (z : Fin m → ℝ) (x : Fin m → ℝ) :
    RT G y β T J z ((T * Pm J) *ᵥ x) = RT G y β T J z ((T * Pm J) *ᵥ (Pm J *ᵥ x)) := by
  rw [mulVec_mulVec, Matrix.mul_assoc, Pm_mul_Pm]

/-- **The tile integral as a truncated Gaussian expectation.** -/
theorem sliceInt_eq (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (T : Matrix (Fin m) (Fin m) ℝ)
    (hdet : T.det ≠ 0) {τ : ℝ} (hTQT : T.transpose * Qw G β * T = τ • (1 : Matrix (Fin m) (Fin m) ℝ))
    (J : Finset (Fin m)) (lo hi w z : Fin m → ℝ) {r : ℝ} (hr : 0 < r) (hlh : ∀ j, j ∉ J → lo j < hi j)
    (hz : ∀ u, FourierAux.Fbeta G y β (T *ᵥ w + u) = FourierAux.Fbeta G y β (z + u))
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (z p.1 + z p.2))
    (hsmall : ∀ b ∈ cubJc J lo hi, ∀ p ∈ FourierAux.edges G,
      |(T *ᵥ extJ J b) p.1 + (T *ᵥ extJ J b) p.2| ≤ 1) :
    sliceInt (fun φ => FourierAux.Fbeta G y β (T *ᵥ φ)) J lo hi w =
      FourierAux.Fbeta G y β z * (((∫ b in cubJc J lo hi, gwt τ (extJ J b) : ℝ) : ℂ) *
        Eset τ (boxJ J lo hi r) (fun x => Complex.exp (RT G y β T J z ((T * Pm J) *ᵥ x)))) := by
  unfold sliceInt
  have hm : MeasurableSet (cubJc J lo hi) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcong : ∫ b in Set.univ.pi (fun j : {j // j ∉ J} => Set.Icc (lo j) (hi j)),
      FourierAux.Fbeta G y β (T *ᵥ (w + extJ J b)) =
      ∫ b in cubJc J lo hi, FourierAux.Fbeta G y β z *
        (Complex.exp (RT G y β T J z ((T * Pm J) *ᵥ extJ J b)) * (gwt τ (extJ J b) : ℂ)) :=
    setIntegral_congr_fun hm fun b hb =>
      tile_integrand G y β T hdet hTQT J w z (extJ J b) hz (Pm_extJ J b) hreg (hsmall b hb)
  rw [hcong, integral_const_mul]
  have hs := slice_eset (τ := τ) J lo hi hr hlh
    (fun x => Complex.exp (RT G y β T J z ((T * Pm J) *ᵥ x))) (fun x => by rw [RT_Pm])
  beta_reduce at hs
  rw [hs]

/-- The exponent of `J₀`: `R = R̃` with `ℓ = iδ`, `γ = 0`, `μ = λ`. -/
theorem Rfull_eq_RG (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) :
    Rfull G y β θ = RG (FourierAux.edges G) (fun j => Complex.I * delta G y β j) (fun _ _ => 0)
      (fun q => (lam β q.1 q.2 : ℂ)) θ := by
  unfold RG
  simp only [zero_mul, sum_const_zero, add_zero]
  unfold Rfull
  rw [mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun j _ => by ring) (sum_congr rfl fun q _ => ?_)
  rw [f3c_ofReal]; push_cast; rfl

end IBoundAux

end RegularSampling.IM
