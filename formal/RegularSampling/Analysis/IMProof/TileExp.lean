/-
  The shifted integrand of [IM] §4.3 (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731) as an exponential:
  with `λ̃_jk = λ̃(λ_jk, z_j + z_k)`, `A_j = Σ_{k∼j} i(λ̃_jk − λ_jk)` and the pair form `B_jk = −(λ̃(1 − λ̃) − λ(1 − λ))/2`
  on the edges,
    `F̃_z(u) = exp(−uᵀQ_wu/2 + Σ_j (iδ_j + A_j)u_j + Σ_{jk} B_jk(u_j + u_k)² + Σ_{jk∈G} f₃(λ̃_jk, u_j + u_k))`
  whenever every edge is in a good regime and `|u_j + u_k| ≤ 1` (`Ftil_eq_exp`). On the range of `T P`, the linear and
  quadratic parts are redistributed through `Π = T P T⁻¹` (`RG_redist`).
-/
import RegularSampling.Analysis.IMProof.TileLT
import RegularSampling.Analysis.IMProof.TileAlg
import RegularSampling.Analysis.IMProof.Inbox

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix Complex FlCAux MainAux

variable {m : ℕ}

/-- `λ̃_jk = λ̃(λ_jk, z_j + z_k)`. -/
noncomputable def lamT (β z : Fin m → ℝ) (j k : Fin m) : ℂ := lamTil (lam β j k) (z j + z k)

theorem lamT_symm (β z : Fin m → ℝ) (j k : Fin m) : lamT β z j k = lamT β z k j := by
  unfold lamT; rw [lam_symm, add_comm (z j)]

/-- `A_j = Σ_{k∼j} i(λ̃_jk − λ_jk)`. -/
noncomputable def Avec (G : Host m) (β z : Fin m → ℝ) : Fin m → ℂ :=
  fun j => ∑ k ∈ univ.filter (fun k => G.adj j k = true), I * (lamT β z j k - lam β j k)

/-- The pair-form coefficients `B_jk = −(λ̃(1 − λ̃) − λ(1 − λ))/2` on the edges `j < k`. -/
noncomputable def Bco (G : Host m) (β z : Fin m → ℝ) : Fin m → Fin m → ℂ :=
  fun j k => if (j, k) ∈ FourierAux.edges G then
    -(lamT β z j k * (1 - lamT β z j k) - lam β j k * (1 - lam β j k)) / 2 else 0

/-- Each edge is counted twice in a sum over vertices and their neighbours (complex weights). -/
theorem sum_adj_eq_two_mul_c (G : Host m) (f : Fin m → Fin m → ℂ) (hf : ∀ j k, f j k = f k j) :
    ∑ j, ∑ k ∈ univ.filter (fun k => G.adj j k = true), f j k = 2 * ∑ p ∈ FourierAux.edges G, f p.1 p.2 := by
  have h1 : ∑ j, ∑ k ∈ univ.filter (fun k => G.adj j k = true), f j k =
      ∑ p ∈ univ.filter (fun p : Fin m × Fin m => G.adj p.1 p.2 = true), f p.1 p.2 := by
    rw [← univ_product_univ, sum_filter, sum_product]
    exact sum_congr rfl fun j _ => by rw [sum_filter]
  rw [h1, ← sum_filter_add_sum_filter_not _ (fun p : Fin m × Fin m => p.1 < p.2), filter_filter, filter_filter]
  have h2 : (univ.filter fun p : Fin m × Fin m => G.adj p.1 p.2 = true ∧ p.1 < p.2) = FourierAux.edges G := by
    ext p; simp [FourierAux.edges, and_comm]
  have h3 : ∑ p ∈ univ.filter (fun p : Fin m × Fin m => G.adj p.1 p.2 = true ∧ ¬ p.1 < p.2), f p.1 p.2 =
      ∑ p ∈ FourierAux.edges G, f p.1 p.2 := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
    · intro p hp
      rw [mem_filter] at hp
      rw [FourierAux.mem_edges, Prod.fst_swap, Prod.snd_swap]
      refine ⟨lt_of_le_of_ne (not_lt.1 hp.2.2) ?_, by rw [G.symm]; exact hp.2.1⟩
      intro h; have := hp.2.1; rw [h, G.loopless] at this; exact Bool.false_ne_true this
    · intro p hp
      rw [FourierAux.mem_edges] at hp
      rw [mem_filter, Prod.fst_swap, Prod.snd_swap]
      exact ⟨mem_univ _, by rw [G.symm]; exact hp.2, not_lt.2 hp.1.le⟩
    · intro p _; simp only [Prod.fst_swap, Prod.snd_swap]; exact hf _ _
  rw [h2, h3]; ring

/-- `Σ_{jk∈G} c_jk (u_j + u_k) = Σ_j (Σ_{k∼j} c_jk) u_j` for symmetric complex `c`. -/
theorem sum_edges_lin_c (G : Host m) (c : Fin m → Fin m → ℂ) (hc : ∀ j k, c j k = c k j) (u : Fin m → ℝ) :
    ∑ p ∈ FourierAux.edges G, c p.1 p.2 * ((u p.1 : ℂ) + u p.2) =
      ∑ j, (∑ k ∈ univ.filter (fun k => G.adj j k = true), c j k) * u j := by
  have h2 := sum_adj_eq_two_mul_c G (fun j k => c j k * ((u j : ℂ) + u k))
    (fun j k => by rw [hc, add_comm (u j : ℂ)])
  have hsw : ∑ j, ∑ k ∈ univ.filter (fun k => G.adj j k = true), c j k * (u k : ℂ) =
      ∑ j, ∑ k ∈ univ.filter (fun k => G.adj j k = true), c j k * (u j : ℂ) := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [G.symm, hc]
  have h3 : ∑ j, ∑ k ∈ univ.filter (fun k => G.adj j k = true), c j k * ((u j : ℂ) + u k) =
      2 * ∑ j, (∑ k ∈ univ.filter (fun k => G.adj j k = true), c j k) * u j := by
    simp only [mul_add, sum_add_distrib, hsw, sum_mul]
    ring
  have : (2 : ℂ) * ∑ p ∈ FourierAux.edges G, c p.1 p.2 * ((u p.1 : ℂ) + u p.2) =
      2 * ∑ j, (∑ k ∈ univ.filter (fun k => G.adj j k = true), c j k) * u j := by rw [← h2, h3]
  exact mul_left_cancel₀ two_ne_zero this

/-- The pair form of `Bco` is its sum over the edges. -/
theorem pairForm_Bco (G : Host m) (β z u : Fin m → ℝ) :
    pairForm (Bco G β z) u = ∑ p ∈ FourierAux.edges G,
      -(lamT β z p.1 p.2 * (1 - lamT β z p.1 p.2) - lam β p.1 p.2 * (1 - lam β p.1 p.2)) / 2 *
        ((u p.1 : ℂ) + u p.2) ^ 2 := by
  unfold pairForm Bco
  simp only [ite_mul, zero_mul]
  rw [← sum_filter]
  congr 1
  ext p; simp

/-- **The shifted integrand as an exponential.** -/
theorem Ftil_eq_exp (G : Host m) (y : Fin m → ℕ) (β z u : Fin m → ℝ)
    (hreg : ∀ p ∈ FourierAux.edges G, Regime (lam β p.1 p.2) (z p.1 + z p.2))
    (hu : ∀ p ∈ FourierAux.edges G, |u p.1 + u p.2| ≤ 1) :
    Ftil G y β z u = exp (-((GaussAux.qf (Qw G β) u / 2 : ℝ) : ℂ) +
      (∑ j, (I * delta G y β j + Avec G β z j) * u j + pairForm (Bco G β z) u +
        ∑ p ∈ FourierAux.edges G, f3c (lamT β z p.1 p.2) ((u p.1 + u p.2 : ℝ) : ℂ))) := by
  have hgood : ∀ p ∈ FourierAux.edges G, GoodMu (lamT β z p.1 p.2) := fun p hp =>
    lamTil_good (lam_mem β p.1 p.2).1 (lam_mem β p.1 p.2).2 (hreg p hp)
  have hfac : ∀ p ∈ FourierAux.edges G,
      (1 + lamTil (lam β p.1 p.2) (z p.1 + z p.2) * (exp (I * ((u p.1 : ℂ) + u p.2)) - 1)) =
        exp (flc (lamT β z p.1 p.2) ((u p.1 + u p.2 : ℝ) : ℂ)) := fun p hp => by
    have hn : ‖((u p.1 + u p.2 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact hu p hp
    have hs := slit_of_good (hgood p hp) hn
    unfold flc
    rw [Complex.exp_log (Complex.slitPlane_ne_zero hs)]
    unfold lamT; push_cast; ring
  unfold Ftil
  rw [prod_congr rfl hfac, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have hfl : ∀ p ∈ FourierAux.edges G, flc (lamT β z p.1 p.2) ((u p.1 + u p.2 : ℝ) : ℂ) =
      f3c (lamT β z p.1 p.2) ((u p.1 + u p.2 : ℝ) : ℂ) + I * ((lam β p.1 p.2 * (u p.1 + u p.2) : ℝ) : ℂ) -
        ((lam β p.1 p.2 * (1 - lam β p.1 p.2) * (u p.1 + u p.2) ^ 2 : ℝ) : ℂ) / 2 +
        I * (lamT β z p.1 p.2 - lam β p.1 p.2) * ((u p.1 : ℂ) + u p.2) +
        -(lamT β z p.1 p.2 * (1 - lamT β z p.1 p.2) - lam β p.1 p.2 * (1 - lam β p.1 p.2)) / 2 *
          ((u p.1 : ℂ) + u p.2) ^ 2 := fun p _ => by
    unfold f3c; push_cast; ring
  rw [sum_congr rfl hfl]
  simp only [sum_add_distrib, sum_sub_distrib]
  rw [← mul_sum, ← sum_div, ← Complex.ofReal_sum, ← Complex.ofReal_sum, sum_edges_lin, ← qf_Qw,
    ← pairForm_Bco]
  have hA : ∑ p ∈ FourierAux.edges G, I * (lamT β z p.1 p.2 - lam β p.1 p.2) * ((u p.1 : ℂ) + u p.2) =
      ∑ j, Avec G β z j * u j := by
    rw [sum_edges_lin_c G (fun j k => I * (lamT β z j k - lam β j k))
      (fun j k => by rw [lamT_symm, lam_symm])]
    rfl
  rw [hA]
  unfold delta
  push_cast
  simp only [add_mul, sum_add_distrib, sub_mul, sum_sub_distrib, mul_sum]
  ring_nf
  simp only [mul_comm, mul_left_comm]
  ring_nf
  rw [Finset.sum_sub_distrib]
  ring

/-! ### Redistribution through `Π = T P T⁻¹` -/

/-- The redistributed linear coefficients `iδ_j + (ΠᵀA)_j`. -/
noncomputable def linR (G : Host m) (y : Fin m → ℕ) (β z : Fin m → ℝ) (Pi : Matrix (Fin m) (Fin m) ℝ) :
    Fin m → ℂ :=
  fun j => I * delta G y β j + ∑ l, (Pi l j : ℂ) * Avec G β z l

/-- The redistributed quadratic coefficients `polar(Πᵀ (pairMat B) Π)`. -/
noncomputable def gamR (G : Host m) (β z : Fin m → ℝ) (Pi : Matrix (Fin m) (Fin m) ℝ) : Fin m → Fin m → ℂ :=
  polar ((cplx Pi).transpose * pairMat (Bco G β z) * cplx Pi)

theorem pairMat_symm (γ : Fin m → Fin m → ℂ) (j k : Fin m) : pairMat γ j k = pairMat γ k j := by
  unfold pairMat
  by_cases h : j = k
  · subst h; ring
  · simp [h, Ne.symm h]; ring

theorem sandwich_symm (Pi : Matrix (Fin m) (Fin m) ℝ) (Bm : Matrix (Fin m) (Fin m) ℂ)
    (hB : ∀ j k, Bm j k = Bm k j) (j k : Fin m) :
    ((cplx Pi).transpose * Bm * cplx Pi) j k = ((cplx Pi).transpose * Bm * cplx Pi) k j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cplx]
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [hB b a]; ring

/-- **Redistribution**: on the range of `Π` (where `Π u = u`), `R̃` with the redistributed coefficients equals `R̃` with
`iδ + A` and `B`. -/
theorem RG_redist (G : Host m) (y : Fin m → ℕ) (β z : Fin m → ℝ) (Pi : Matrix (Fin m) (Fin m) ℝ)
    (μ : Fin m × Fin m → ℂ) (u : Fin m → ℝ) (hu : Pi *ᵥ u = u) :
    RG (FourierAux.edges G) (linR G y β z Pi) (gamR G β z Pi) μ u =
      RG (FourierAux.edges G) (fun j => I * delta G y β j + Avec G β z j) (Bco G β z) μ u := by
  have h1 : ∑ j, linR G y β z Pi j * (u j : ℂ) = ∑ j, (I * delta G y β j + Avec G β z j) * (u j : ℂ) := by
    simp only [linR, add_mul, sum_add_distrib]
    rw [lin_redist Pi (Avec G β z) u hu]
  have h2 : pairForm (gamR G β z Pi) u = pairForm (Bco G β z) u := by
    unfold gamR
    rw [polar_eq _ (sandwich_symm Pi _ (pairMat_symm _)), quad_redist Pi _ u hu, ← pairForm_eq_quad]
  unfold pairForm at h2
  unfold RG
  rw [h1, h2]

end IBoundAux

end RegularSampling.IM
