/-
  [IM] (arXiv:2508.18731) §4.2–4.4 and Appendix B: the integral of `F_β` over `N₀ − 𝓑₀` is `O(m^{−p}) |J₀|`
  (`near0_proof`). In `φ = T⁻¹θ` coordinates, `H(φ) = F*(Tφ)` is periodic for the lattice `M ℤ^m`, `M = 2πT⁻¹`, whose
  basic cell is `T⁻¹(−π, π]^m`; Theorem `MishaMagic` (`Misha.lean`) bounds `|∫_{B − U(ρ)} H|` by
  `∫_{B_abs} |H|` (`B_abs = B − 𝓑_φ`, small by Lemma `goodplaces` (b, c)) plus tile integrals (Corollary `Ibound`).
  * `F*` here is `F_β` where more than half of the coordinates satisfy `cos θ_j > 0`, else `0`. ([IM] §4.4 writes
    `#{j : |θ_j|_{2π} ≤ π/2} ≤ n/2`; the application to `MishaMagic` needs `F*` to vanish near `π·1`, so the
    inequality must go the other way. Our split `N₀` already has the right side.)
  * `𝓑_θ(η)`, `𝓑_θ^π(η)`, `𝓑_φ` are [IM] (bdefs); `𝓑_φ` uses the threshold `ρ/(18κ²)`, half of the threshold that
    (i) of `MishaMagic` gives (Correction 8 of `notes/im_explicit.md`).
-/
import RegularSampling.Analysis.IMProof.BoxingDefs
import RegularSampling.Analysis.IMProof.Misha
import RegularSampling.Analysis.IMProof.Asymp

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory MishaAux

variable {m : ℕ}

/-- `F*(θ)`: `F_β(θ)` if `cos θ_j > 0` for more than half of the `j`, else `0`. -/
noncomputable def Fstar (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) : ℂ :=
  if m < 2 * (univ.filter fun j => 0 < Real.cos (θ j)).card then FourierAux.Fbeta G y β θ else 0

/-- `Σ_{j ∈ M(x, t)} x_j²`, where `M(x, t) = {j : |x_j| > t}`. -/
noncomputable def sqOut (t : ℝ) (x : Fin m → ℝ) : ℝ := ∑ j, if t < |x j| then x j ^ 2 else 0

/-- [IM] (bdefs): `𝓑_θ(η) = {θ ∈ [−π, π]^m : Σ_{j ∈ M(θ, ηρ)} θ_j² ≤ cap}` (`t = ηρ`, `cap = b(η) m^{−σ} Λ^{−1}`). -/
noncomputable def Btheta (m : ℕ) (t cap : ℝ) : Set (Fin m → ℝ) := FourierAux.box ∩ {θ | sqOut t θ ≤ cap}

/-- `𝓑_θ^π(η) = 𝓑_θ(η) + π·1 (mod 2π)`: the same condition for the distances `π − |θ_j|` to `±π`. -/
noncomputable def BthetaPi (m : ℕ) (t cap : ℝ) : Set (Fin m → ℝ) :=
  FourierAux.box ∩ {θ | sqOut t (fun j => Real.pi - |θ j|) ≤ cap}

/-- [IM] (bdefs): `𝓑_φ = {φ : Σ_{j ∈ M(φ, r)} φ_j² ≤ cap}` (`cap = m^{−σ+ε} Λ^{−1}`). -/
def Bphi (m : ℕ) (r cap : ℝ) : Set (Fin m → ℝ) := {φ | sqOut r φ ≤ cap}

/-- The lattice matrix `M = 2πT⁻¹` of `φ ↦ F*(Tφ)`. -/
noncomputable def Mlat (T : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ := (2 * Real.pi) • T⁻¹


theorem det_ne_of_goodT {Q : Matrix (Fin m) (Fin m) ℝ} {s K : ℝ} {T : Matrix (Fin m) (Fin m) ℝ}
    (hT : GoodT Q s K T) : T.det ≠ 0 := by
  intro h0
  have h := congrArg Matrix.det hT.diag
  rw [det_mul, det_mul, det_one, h0, mul_zero] at h
  exact zero_ne_one h

theorem Mlat_inv {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.det ≠ 0) : (Mlat T)⁻¹ = (2 * Real.pi)⁻¹ • T := by
  refine Matrix.inv_eq_left_inv ?_
  unfold Mlat
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (by positivity),
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hT), one_smul]

/-- The diagonal of `Q_w/(Λm)` lies in `[e^{−6C}/2, e^{6C}]` (from `lambdarange` and `m − 3 ≤ g_j ≤ m`). -/
theorem Qw_diag_bounds (a b σ B C : ℝ) (hσ0 : 0 < σ) (hB : 0 < B) (hC : 0 < C) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β → ∀ j,
      Real.exp (-(6 * C)) / 2 ≤ Qw G β j j / (bigLambda G y * m) ∧
        Qw G β j j / (bigLambda G y * m) ≤ Real.exp (6 * C) := by
  obtain ⟨m₁, hlb⟩ := lam_bounds a b σ B C hσ0 hB hC
  refine ⟨max m₁ 6, fun m hm G y β hcore j => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast (by omega : 6 ≤ m)
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  have hd0 := density_nonneg G y
  have hd1 := density_le_one G y hcore.le_host
  have hterm : ∀ l, Real.exp (-(6 * C)) * bigLambda G y ≤ lam β j l * (1 - lam β j l) ∧
      lam β j l * (1 - lam β j l) ≤ Real.exp (6 * C) * bigLambda G y := fun l => by
    obtain ⟨h1, h2, h3, h4⟩ := hlb m (by omega) G y β hcore j l
    have hl := lam_mem β j l
    unfold bigLambda
    have e6 : Real.exp (-(6 * C)) = Real.exp (-(3 * C)) * Real.exp (-(3 * C)) := by
      rw [← Real.exp_add]; ring_nf
    have e6' : Real.exp (6 * C) = Real.exp (3 * C) * Real.exp (3 * C) := by rw [← Real.exp_add]; ring_nf
    constructor
    · calc Real.exp (-(6 * C)) * (density G y * (1 - density G y))
          = (Real.exp (-(3 * C)) * density G y) * (Real.exp (-(3 * C)) * (1 - density G y)) := by rw [e6]; ring
        _ ≤ lam β j l * (1 - lam β j l) := mul_le_mul h1 h3 (by positivity) hl.1.le
    · calc lam β j l * (1 - lam β j l)
          ≤ (Real.exp (3 * C) * density G y) * (Real.exp (3 * C) * (1 - density G y)) :=
            mul_le_mul h2 h4 (by linarith [hl.2]) (by positivity)
        _ = Real.exp (6 * C) * (density G y * (1 - density G y)) := by rw [e6']; ring
  have hQ : Qw G β j j = ∑ l ∈ univ.filter (fun l => G.adj j l = true), lam β j l * (1 - lam β j l) := by
    simp [Qw]
  have hcard : ((univ.filter fun l => G.adj j l = true).card : ℝ) = hostDeg G j := rfl
  have hdeg1 : (m : ℝ) - 3 ≤ hostDeg G j := by
    have := hostDeg_ge G hcore.host j
    have : (m : ℝ) ≤ hostDeg G j + 3 := by exact_mod_cast this
    linarith
  have hdeg2 : (hostDeg G j : ℝ) ≤ m := by
    have : hostDeg G j ≤ m := (card_le_univ _).trans (by simp)
    exact_mod_cast this
  have hlo : (hostDeg G j : ℝ) * (Real.exp (-(6 * C)) * bigLambda G y) ≤ Qw G β j j := by
    rw [hQ, ← hcard, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun l _ => (hterm l).1
  have hhi : Qw G β j j ≤ (hostDeg G j : ℝ) * (Real.exp (6 * C) * bigLambda G y) := by
    rw [hQ, ← hcard, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun l _ => (hterm l).2
  have hs : 0 < bigLambda G y * m := mul_pos hΛ hmr
  have he : 0 < Real.exp (-(6 * C)) := Real.exp_pos _
  constructor
  · rw [le_div_iff₀ hs]
    have : (m : ℝ) / 2 ≤ hostDeg G j := by linarith
    nlinarith [mul_le_mul_of_nonneg_right this (mul_pos he hΛ).le]
  · rw [div_le_iff₀ hs]
    nlinarith [mul_le_mul_of_nonneg_right hdeg2 (mul_pos (Real.exp_pos (6 * C)) hΛ).le]

/-! ### Leaves -/

section Leaves

variable (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C)
include hσ0 hσ1 hB hC

set_option linter.unusedSectionVars false in
/-- `0 < ρ ≤ r` for large `m`, once `ε < σ/2` (`ρ ≤ B^{−1/2} m^{−σ/2+ε}`). -/
theorem rho_small (r : ℝ) (hr : 0 < r) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      0 < rho G y ε ∧ rho G y ε ≤ r := by
  refine ⟨σ / 4, by positivity, fun ε hε hεle => ?_⟩
  have hB' : 0 < B ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos hB _
  obtain ⟨m₀, hm₀⟩ := eventually_rpow_le (a := -σ / 2 + ε) (by linarith) (div_pos hr hB')
  refine ⟨max m₀ 1, fun m hm G y β hcore => ?_⟩
  have hmpos : 0 < m := by omega
  refine ⟨rho_pos_of_core hcore hB hmpos ε, (rho_le_of_core hcore hB hmpos ε).trans ?_⟩
  have := hm₀ m (by omega)
  rw [le_div_iff₀ hB'] at this
  linarith

/-- **`2πT⁻¹` satisfies (M_property)** ([IM] proof of `boxingOK`, from Lemma `quadform` (c)): `T` and `T⁻¹` are within
`K/m` of `D^{∓1/2}`, and `D = diag(Q_w)/(Λm)` has entries in a fixed interval by Lemma `lambdarange`. -/
theorem mprop_goodT (K : ℝ) : ∃ κ ≥ 1, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ),
    IMCore 2 a b σ B C G y β → ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T → MProp κ (Mlat T) := by
  obtain ⟨m₁, hD⟩ := Qw_diag_bounds a b σ B C hσ0 hB hC
  set dlo := Real.exp (-(6 * C)) / 2 with hdlo_def
  set dhi := Real.exp (6 * C) with hdhi_def
  have hdlo : 0 < dlo := by positivity
  have hdhi : 0 < dhi := by positivity
  set sA := dlo ^ ((1 : ℝ) / 2)
  set sB := dhi ^ ((1 : ℝ) / 2)
  set iA := dhi ^ (-(1 : ℝ) / 2)
  set iB := dlo ^ (-(1 : ℝ) / 2)
  have hsA : 0 < sA := Real.rpow_pos_of_pos hdlo _
  have hsB : 0 < sB := Real.rpow_pos_of_pos hdhi _
  have hiA : 0 < iA := Real.rpow_pos_of_pos hdhi _
  have hiB : 0 < iB := Real.rpow_pos_of_pos hdlo _
  have hπ : 0 < 2 * Real.pi := by positivity
  have hπ1 : (2 * Real.pi)⁻¹ ≤ 2 * Real.pi := by
    rw [inv_le_iff_one_le_mul₀ hπ]; nlinarith [Real.pi_gt_three]
  set κ := max (max (max (2 * Real.pi * (sB + sA)) (Real.pi * sA)⁻¹)
    (max ((2 * Real.pi)⁻¹ * (iB + iA)) ((2 * Real.pi)⁻¹ * (iA / 2))⁻¹)) (max (2 * Real.pi * |K|) 1) with hκdef
  have k1 : 2 * Real.pi * (sB + sA) ≤ κ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have k2 : (Real.pi * sA)⁻¹ ≤ κ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have k3 : (2 * Real.pi)⁻¹ * (iB + iA) ≤ κ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have k4 : ((2 * Real.pi)⁻¹ * (iA / 2))⁻¹ ≤ κ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have k5 : 2 * Real.pi * |K| ≤ κ := (le_max_left _ _).trans (le_max_right _ _)
  have k6 : 1 ≤ κ := (le_max_right _ _).trans (le_max_right _ _)
  have hκpos : 0 < κ := by linarith
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (2 * |K| / min sA iA)
  refine ⟨κ, k6, max m₁ (max m₂ 1), fun m hm G y β hcore T hT => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hdet := det_ne_of_goodT hT
  have hKm : |K| / m ≤ min sA iA / 2 := by
    have h1 : 2 * |K| / min sA iA < m := lt_of_lt_of_le hm₂ (by exact_mod_cast (by omega : m₂ ≤ m))
    rw [div_lt_iff₀ (lt_min hsA hiA)] at h1
    rw [div_le_iff₀ hmr]; linarith
  have hKmA : |K| / m ≤ sA / 2 := hKm.trans (by gcongr; exact min_le_left _ _)
  have hKmI : |K| / m ≤ iA / 2 := hKm.trans (by gcongr; exact min_le_right _ _)
  have hKK : K / m ≤ |K| / m := div_le_div_of_nonneg_right (le_abs_self K) hmr.le
  have hDj := hD m (by omega) G y β hcore
  -- the diagonal of `D^{±1/2}`
  have hsq : ∀ j, sA ≤ (Qw G β j j / (bigLambda G y * m)) ^ ((1 : ℝ) / 2) ∧
      (Qw G β j j / (bigLambda G y * m)) ^ ((1 : ℝ) / 2) ≤ sB := fun j =>
    ⟨Real.rpow_le_rpow hdlo.le (hDj j).1 (by norm_num), Real.rpow_le_rpow (hdlo.le.trans (hDj j).1) (hDj j).2 (by norm_num)⟩
  have hisq : ∀ j, iA ≤ (Qw G β j j / (bigLambda G y * m)) ^ (-(1 : ℝ) / 2) ∧
      (Qw G β j j / (bigLambda G y * m)) ^ (-(1 : ℝ) / 2) ≤ iB := fun j =>
    ⟨Real.rpow_le_rpow_of_nonpos (hdlo.trans_le (hDj j).1) (hDj j).2 (by norm_num),
      Real.rpow_le_rpow_of_nonpos hdlo (hDj j).1 (by norm_num)⟩
  have hTinv : ∀ j, sA / 2 ≤ T⁻¹ j j ∧ T⁻¹ j j ≤ sB + sA := fun j => by
    have h := hT.nearInv j j
    simp only [↓reduceIte] at h
    have h' := abs_le.mp h
    constructor <;> linarith [(hsq j).1, (hsq j).2]
  have hTd : ∀ j, iA / 2 ≤ T j j ∧ T j j ≤ iB + iA := fun j => by
    have h := hT.near j j
    simp only [↓reduceIte] at h
    have h' := abs_le.mp h
    constructor <;> linarith [(hisq j).1, (hisq j).2]
  have hMe : ∀ j k, Mlat T j k = 2 * Real.pi * T⁻¹ j k := fun j k => by simp [Mlat]
  have hMi : ∀ j k, (Mlat T)⁻¹ j k = (2 * Real.pi)⁻¹ * T j k := fun j k => by
    rw [Mlat_inv hdet]; simp
  refine ⟨?_, fun j => ⟨?_, ?_⟩, fun j k hjk => ?_, fun j => ⟨?_, ?_⟩, fun j k hjk => ?_⟩
  · unfold Mlat
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hπ.ne') (Matrix.isUnit_nonsing_inv_det T (isUnit_iff_ne_zero.mpr hdet)).ne_zero
  · rw [hMe, inv_le_comm₀ hκpos (by nlinarith [(hTinv j).1])]
    refine le_trans ?_ k2
    rw [inv_le_inv₀ (by nlinarith [(hTinv j).1]) (by positivity)]
    nlinarith [(hTinv j).1, Real.pi_pos]
  · rw [hMe]; exact le_trans (by nlinarith [(hTinv j).2, Real.pi_pos]) k1
  · rw [hMe, abs_mul, abs_of_pos hπ]
    have h := hT.nearInv j k
    simp only [hjk, ↓reduceIte, sub_zero] at h
    calc 2 * Real.pi * |T⁻¹ j k| ≤ 2 * Real.pi * (|K| / m) := by gcongr; exact h.trans hKK
      _ = 2 * Real.pi * |K| / m := by ring
      _ ≤ κ / m := by gcongr
  · have hTj : 0 < T j j := lt_of_lt_of_le (by positivity) (hTd j).1
    rw [hMi, inv_le_comm₀ hκpos (mul_pos (inv_pos.mpr hπ) hTj)]
    refine le_trans ?_ k4
    rw [inv_le_inv₀ (mul_pos (inv_pos.mpr hπ) hTj) (by positivity)]
    exact mul_le_mul_of_nonneg_left (hTd j).1 (by positivity)
  · rw [hMi]; exact le_trans (mul_le_mul_of_nonneg_left (hTd j).2 (by positivity)) k3
  · rw [hMi, abs_mul, abs_of_pos (inv_pos.mpr hπ)]
    have h := hT.near j k
    simp only [hjk, ↓reduceIte, sub_zero] at h
    calc (2 * Real.pi)⁻¹ * |T j k| ≤ (2 * Real.pi)⁻¹ * (|K| / m) := by gcongr; exact h.trans hKK
      _ ≤ 2 * Real.pi * (|K| / m) := mul_le_mul_of_nonneg_right hπ1 (by positivity)
      _ = 2 * Real.pi * |K| / m := by ring
      _ ≤ κ / m := by gcongr

/-- **[IM] Lemma `goodplaces` (b)**: outside `𝓑_θ(η) ∪ 𝓑_θ^π(η)`, `∫ |F_β| = O(m^{−p}) |J₀|` (from Lemmas
`firstcut`, `secondcut`, `thirdcut`; [IM] has `e^{−Ω(log² m)}`). -/
theorem goodplaces_b (η : ℝ) (hη : 0 < η) : ∃ b₀ > 0, ∀ bb ≥ b₀, BoxEv p a b σ B C fun {m} G y β T ε e =>
    ∫ t in FourierAux.box \ (Btheta m (η * rho G y ε) (bb * (m : ℝ) ^ (-σ) / bigLambda G y) ∪
        BthetaPi m (η * rho G y ε) (bb * (m : ℝ) ^ (-σ) / bigLambda G y)), ‖FourierAux.Fbeta G y β t‖ ≤
      e * ‖J0 G y β T (rho G y ε)‖ := by
  sorry

set_option linter.unusedSectionVars false in
/-- **[IM] Lemma `goodplaces` (c)**: for every threshold `c₀ρ` there is `η > 0` with `T⁻¹ 𝓑_θ(η) ⊆ 𝓑_φ`. -/
theorem goodplaces_c (K c₀ : ℝ) (hc₀ : 0 < c₀) : ∃ η > 0, ∀ bb > 0, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
        ∀ θ ∈ Btheta m (η * rho G y ε) (bb * (m : ℝ) ^ (-σ) / bigLambda G y),
          T⁻¹ *ᵥ θ ∈ Bphi m (c₀ * rho G y ε) ((m : ℝ) ^ (-σ + ε) / bigLambda G y) := by
  set u := |K| + 1 with hu
  have hu1 : 1 ≤ u := by rw [hu]; linarith [abs_nonneg K]
  have hupos : 0 < u := by linarith
  refine ⟨c₀ / (3 * u), by positivity, fun bb hbb => ⟨1, one_pos, fun ε hε _ => ?_⟩⟩
  set η := c₀ / (3 * u) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨m₁, hm₁⟩ := exists_rpow_ge (by linarith : 0 < σ + 2 * ε) (bb / η ^ 2)
  obtain ⟨m₂, hm₂⟩ := exists_rpow_ge hε (10 * u ^ 2 * bb)
  refine ⟨max (max m₁ m₂) 1, fun m hm G y β hcore T hT θ hθ => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  have hρpos := rho_pos_of_core hcore hB hmpos ε
  have hρ2 := rho_sq hΛ hmpos ε
  set ρ := rho G y ε with hρdef
  obtain ⟨_, hsq⟩ := hθ
  simp only [Set.mem_ofPred_eq] at hsq
  set sq := sqOut (η * ρ) θ with hsqdef
  have hsq0 : 0 ≤ sq := sum_nonneg fun j _ => by split_ifs <;> positivity
  have hK0 : 0 ≤ K := (sum_nonneg fun k _ => abs_nonneg _).trans (hT.rowInv ⟨0, hmpos⟩)
  -- entries of `T⁻¹`
  have hdiag : ∀ j, |T⁻¹ j j| ≤ u := fun j =>
    (single_le_sum (f := fun k => |T⁻¹ j k|) (fun k _ => abs_nonneg _) (mem_univ j)).trans
      ((hT.rowInv j).trans (by rw [hu]; linarith [le_abs_self K]))
  have hoff : ∀ j k, j ≠ k → |T⁻¹ j k| ≤ u / m := fun j k hjk => by
    have := hT.nearInv j k
    simp only [hjk, ↓reduceIte, sub_zero] at this
    exact this.trans (div_le_div_of_nonneg_right (by rw [hu]; linarith [le_abs_self K]) hmr.le)
  -- `sq ≤ m η² ρ²`
  have hsq_small : sq ≤ m * (η * ρ) ^ 2 := by
    have h1 := hm₁ m (by omega)
    rw [div_le_iff₀ (by positivity)] at h1
    have e1 : (m : ℝ) * (η * ρ) ^ 2 = η ^ 2 * (m : ℝ) ^ (2 * ε) / bigLambda G y := by
      have e0 : (m : ℝ) * (m : ℝ) ^ (-1 + 2 * ε) = (m : ℝ) ^ (2 * ε) := by
        rw [mul_comm, ← Real.rpow_add_one hmr.ne']; congr 1; ring
      rw [mul_pow, hρ2, ← e0]
      field_simp
    have e2 : bb * (m : ℝ) ^ (-σ) ≤ η ^ 2 * (m : ℝ) ^ (2 * ε) := by
      have h3 : bb * (m : ℝ) ^ (-σ) ≤ η ^ 2 * (m : ℝ) ^ (σ + 2 * ε) * (m : ℝ) ^ (-σ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rwa [mul_assoc, ← Real.rpow_add hmr, show σ + 2 * ε + -σ = 2 * ε by ring] at h3
    rw [e1]
    exact hsq.trans (div_le_div_of_nonneg_right e2 hΛ.le)
  -- `Σ_k |θ_k| ≤ m ηρ + sq/(ηρ)`
  have hsum_abs : ∑ k, |θ k| ≤ m * (η * ρ) + sq / (η * ρ) := by
    have hterm : ∀ k, |θ k| ≤ η * ρ + (if η * ρ < |θ k| then θ k ^ 2 else 0) / (η * ρ) := fun k => by
      split_ifs with h
      · have : |θ k| ≤ θ k ^ 2 / (η * ρ) := by
          rw [le_div_iff₀ (by positivity), ← sq_abs (θ k), pow_two]
          exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)
        linarith [mul_pos hηpos hρpos]
      · rw [zero_div, add_zero]; exact not_lt.mp h
    calc ∑ k, |θ k| ≤ ∑ k, (η * ρ + (if η * ρ < |θ k| then θ k ^ 2 else 0) / (η * ρ)) := sum_le_sum fun k _ => hterm k
      _ = m * (η * ρ) + sq / (η * ρ) := by
          rw [sum_add_distrib, ← sum_div, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsqdef, sqOut]
  -- `|φ_j| ≤ u |θ_j| + 2uηρ`
  have hphi : ∀ j, |(T⁻¹ *ᵥ θ) j| ≤ u * |θ j| + 2 * u * (η * ρ) := fun j => by
    have hterm : ∀ k, |T⁻¹ j k| * |θ k| ≤ (if k = j then u * |θ j| else 0) + u / m * |θ k| := fun k => by
      by_cases hk : k = j
      · subst hk
        simp only [↓reduceIte]
        nlinarith [mul_le_mul_of_nonneg_right (hdiag k) (abs_nonneg (θ k)), abs_nonneg (θ k),
          div_nonneg hupos.le hmr.le]
      · simp only [hk, ↓reduceIte, zero_add]
        exact mul_le_mul_of_nonneg_right (hoff j k (Ne.symm hk)) (abs_nonneg _)
    have hE : u / m * ∑ k, |θ k| ≤ 2 * u * (η * ρ) := by
      calc u / m * ∑ k, |θ k| ≤ u / m * (m * (η * ρ) + sq / (η * ρ)) :=
            mul_le_mul_of_nonneg_left hsum_abs (by positivity)
        _ = u * (η * ρ) + u * (sq / (m * (η * ρ))) := by field_simp
        _ ≤ u * (η * ρ) + u * (η * ρ) := by
            gcongr
            rw [div_le_iff₀ (by positivity)]
            nlinarith [hsq_small]
        _ = 2 * u * (η * ρ) := by ring
    calc |(T⁻¹ *ᵥ θ) j| = |∑ k, T⁻¹ j k * θ k| := rfl
      _ ≤ ∑ k, |T⁻¹ j k| * |θ k| := (abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
      _ ≤ ∑ k, ((if k = j then u * |θ j| else 0) + u / m * |θ k|) := sum_le_sum fun k _ => hterm k
      _ = u * |θ j| + u / m * ∑ k, |θ k| := by
          rw [sum_add_distrib, sum_ite_eq', mul_sum]; simp only [mem_univ, ↓reduceIte]
      _ ≤ u * |θ j| + 2 * u * (η * ρ) := by linarith
  -- termwise comparison of the two sums
  have hc₀ : c₀ * ρ = 3 * u * (η * ρ) := by rw [hη]; field_simp
  show sqOut (c₀ * ρ) (T⁻¹ *ᵥ θ) ≤ (m : ℝ) ^ (-σ + ε) / bigLambda G y
  have hcmp : sqOut (c₀ * ρ) (T⁻¹ *ᵥ θ) ≤ 10 * u ^ 2 * sq := by
    rw [hsqdef, sqOut, sqOut, mul_sum]
    refine sum_le_sum fun j _ => ?_
    split_ifs with h1 h2
    · have h3 := hphi j
      have h4 : |(T⁻¹ *ᵥ θ) j| ≤ 3 * u * |θ j| := by nlinarith
      rw [← sq_abs ((T⁻¹ *ᵥ θ) j), ← sq_abs (θ j)]
      nlinarith [abs_nonneg ((T⁻¹ *ᵥ θ) j), abs_nonneg (θ j)]
    · exfalso
      have h3 := hphi j
      rw [hc₀] at h1
      nlinarith [not_lt.mp h2]
    · positivity
    · simp
  have hfin : 10 * u ^ 2 * sq ≤ (m : ℝ) ^ (-σ + ε) / bigLambda G y := by
    have h1 := hm₂ m (by omega)
    calc 10 * u ^ 2 * sq ≤ 10 * u ^ 2 * (bb * (m : ℝ) ^ (-σ) / bigLambda G y) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (10 * u ^ 2 * bb) * (m : ℝ) ^ (-σ) / bigLambda G y := by ring
      _ ≤ (m : ℝ) ^ ε * (m : ℝ) ^ (-σ) / bigLambda G y := by gcongr
      _ = (m : ℝ) ^ (-σ + ε) / bigLambda G y := by rw [← Real.rpow_add hmr, add_comm]
  exact hcmp.trans hfin

/-- `F* = 0` on `𝓑_θ^π(η)`: there `#{j : π − |θ_j| > ηρ} ≤ (b/η²) m^{1−σ−2ε} < m/2`, and the other coordinates
have `|θ_j| ≥ π − ηρ > π/2`. -/
theorem fstar_pi (η : ℝ) (hη : 0 < η) (bb : ℝ) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∀ θ ∈ BthetaPi m (η * rho G y ε) (bb * (m : ℝ) ^ (-σ) / bigLambda G y), Fstar G y β θ = 0 := by
  obtain ⟨ε₁, hε₁, hrs⟩ := rho_small a b σ B C hσ0 hσ1 hB hC (Real.pi / (2 * η)) (by positivity)
  refine ⟨ε₁, hε₁, fun ε hε hεle => ?_⟩
  obtain ⟨m₁, hm₁⟩ := hrs ε hε hεle
  obtain ⟨m₂, hm₂⟩ := exists_rpow_ge (by linarith : 0 < σ + 2 * ε) (2 * |bb| / η ^ 2)
  refine ⟨max (max m₁ m₂) 1, fun m hm G y β hcore θ hθ => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  obtain ⟨hρpos, hρle⟩ := hm₁ m (by omega) G y β hcore
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  have hρ2 := rho_sq hΛ hmpos ε
  have hηρ : η * rho G y ε ≤ Real.pi / 2 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * η)] at hρle
    linarith
  obtain ⟨hbox, hsq⟩ := hθ
  simp only [Set.mem_ofPred_eq] at hsq
  set S := (univ.filter fun j => η * rho G y ε < |(Real.pi - |θ j|)|) with hSdef
  have hsub : (univ.filter fun j => 0 < Real.cos (θ j)) ⊆ S := by
    intro j hj
    simp only [hSdef, mem_filter, mem_univ, true_and] at hj ⊢
    have hθj : |θ j| ≤ Real.pi := abs_le.mpr ⟨(hbox j (Set.mem_univ _)).1, (hbox j (Set.mem_univ _)).2⟩
    have h1 := (cos_pos_iff_abs hθj).mp hj
    rw [abs_of_nonneg (by linarith : 0 ≤ Real.pi - |θ j|)]
    linarith
  have hS : (S.card : ℝ) * (η * rho G y ε) ^ 2 ≤ bb * (m : ℝ) ^ (-σ) / bigLambda G y := by
    refine le_trans ?_ hsq
    simp only [sqOut]
    rw [← sum_filter]
    calc (S.card : ℝ) * (η * rho G y ε) ^ 2 = ∑ _j ∈ S, (η * rho G y ε) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ S, (Real.pi - |θ j|) ^ 2 := sum_le_sum fun j hj => by
          have h := (mem_filter.mp hj).2
          rw [← sq_abs (Real.pi - |θ j|)]
          exact pow_le_pow_left₀ (by positivity) h.le 2
  have hA : (S.card : ℝ) * η ^ 2 * (m : ℝ) ^ (-1 + 2 * ε) ≤ bb * (m : ℝ) ^ (-σ) := by
    calc (S.card : ℝ) * η ^ 2 * (m : ℝ) ^ (-1 + 2 * ε) = bigLambda G y * ((S.card : ℝ) * (η * rho G y ε) ^ 2) := by
          rw [mul_pow, hρ2]; field_simp
      _ ≤ bigLambda G y * (bb * (m : ℝ) ^ (-σ) / bigLambda G y) := mul_le_mul_of_nonneg_left hS hΛ.le
      _ = bb * (m : ℝ) ^ (-σ) := by field_simp
  have hbb : bb * (m : ℝ) ^ (-σ) ≤ |bb| * (m : ℝ) ^ (-σ) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hK : 2 * |bb| ≤ η ^ 2 * (m : ℝ) ^ (σ + 2 * ε) := by
    have := hm₂ m (by omega)
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have e1 : (m : ℝ) ^ (-1 + 2 * ε) * m = (m : ℝ) ^ (2 * ε) := by
    rw [← Real.rpow_add_one hmr.ne']; congr 1; ring
  have e2 : (m : ℝ) ^ (σ + 2 * ε) * (m : ℝ) ^ (-σ) = (m : ℝ) ^ (2 * ε) := by
    rw [← Real.rpow_add hmr]; congr 1; ring
  have hp : 0 < η ^ 2 * (m : ℝ) ^ (2 * ε) := by positivity
  have key : 2 * (S.card : ℝ) * (η ^ 2 * (m : ℝ) ^ (2 * ε)) ≤ m * (η ^ 2 * (m : ℝ) ^ (2 * ε)) := by
    calc 2 * (S.card : ℝ) * (η ^ 2 * (m : ℝ) ^ (2 * ε))
        = 2 * ((S.card : ℝ) * η ^ 2 * (m : ℝ) ^ (-1 + 2 * ε)) * m := by rw [← e1]; ring
      _ ≤ 2 * (|bb| * (m : ℝ) ^ (-σ)) * m := by
          have := hA.trans hbb
          have hm0 : (0 : ℝ) ≤ m := hmr.le
          nlinarith
      _ = (2 * |bb|) * (m : ℝ) ^ (-σ) * m := by ring
      _ ≤ (η ^ 2 * (m : ℝ) ^ (σ + 2 * ε)) * (m : ℝ) ^ (-σ) * m := by
          have h0 : (0 : ℝ) ≤ (m : ℝ) ^ (-σ) * m := by positivity
          nlinarith
      _ = m * (η ^ 2 * (m : ℝ) ^ (2 * ε)) := by
          rw [mul_assoc (η ^ 2), e2]; ring
  have h2S : 2 * (S.card : ℝ) ≤ m := le_of_mul_le_mul_right key hp
  have hcount : 2 * (univ.filter fun j => 0 < Real.cos (θ j)).card ≤ m := by
    have h1 : (univ.filter fun j => 0 < Real.cos (θ j)).card ≤ S.card := card_le_card hsub
    have h2 : 2 * S.card ≤ m := by exact_mod_cast h2S
    omega
  unfold Fstar
  simp [not_lt.mpr hcount]

/-- **(ii) ⇒ [IM] Assumption `assumeoutside` (b)** (Correction 8 of `notes/im_explicit.md`, the lattice wrap): the
base point of a tile has `Σ_{j ∈ J} w_j² ≤ 2 m^{−σ+ε} Λ^{−1}`. -/
theorem tile_sum (κ : ℝ) (hκ : 1 ≤ κ) (K : ℝ) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T → MProp κ (Mlat T) →
        ∀ J lo hi w, Tile (Mlat T) (rho G y ε)
            (cellB (Mlat T) \ Bphi m (rho G y ε / (18 * κ ^ 2)) ((m : ℝ) ^ (-σ + ε) / bigLambda G y)) J lo hi w →
          ∑ j ∈ J, w j ^ 2 ≤ 2 * ((m : ℝ) ^ (-σ + ε) / bigLambda G y) := by
  sorry

/-- On a tile `F*(Tφ) = F_β(Tφ)`: for `j ∉ J`, `|(Tφ)_j| ≤ ‖T‖_∞ (4ρ/3) + (K/m) Σ_{k ∈ J} |φ_k| < π/2`, and
`|J| ≤ 162κ⁴ m^{1−σ−ε} < m/2`. -/
theorem fstar_tile (κ : ℝ) (hκ : 1 ≤ κ) (K : ℝ) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
        ∀ (J : Finset (Fin m)) (φ : Fin m → ℝ), (∀ j, j ∉ J → |φ j| ≤ 4 / 3 * rho G y ε) →
          (∀ j ∈ J, rho G y ε / (9 * κ ^ 2) < |φ j|) →
          ∑ j ∈ J, φ j ^ 2 ≤ 2 * ((m : ℝ) ^ (-σ + ε) / bigLambda G y) →
            Fstar G y β (T *ᵥ φ) = FourierAux.Fbeta G y β (T *ᵥ φ) := by
  have hκpos : 0 < κ := by linarith
  obtain ⟨ε₁, hε₁, hrs⟩ := rho_small a b σ B C hσ0 hσ1 hB hC (1 / (3 * |K| + 1)) (by positivity)
  refine ⟨ε₁, hε₁, fun ε hε hεle => ?_⟩
  obtain ⟨m₁, hm₁⟩ := hrs ε hε hεle
  obtain ⟨m₂, hm₂⟩ := eventually_rpow_le (a := -σ - ε) (by linarith) (by positivity : (0 : ℝ) < 1 / (648 * κ ^ 4))
  refine ⟨max (max m₁ m₂) 1, fun m hm G y β hcore T hT J φ hout hin hsum => ?_⟩
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  obtain ⟨hρpos, hρle⟩ := hm₁ m (by omega) G y β hcore
  have hΛ := bigLambda_pos_of_core hcore hB hmpos
  have hρ2 := rho_sq hΛ hmpos ε
  set ρ := rho G y ε with hρdef
  set Q := (m : ℝ) ^ (-σ - ε) with hQdef
  have hQ : Q ≤ 1 / (648 * κ ^ 4) := hm₂ m (by omega)
  have hQ0 : 0 ≤ Q := by positivity
  have hK0 : 0 ≤ K := (sum_nonneg fun k _ => abs_nonneg _).trans (hT.row ⟨0, hmpos⟩)
  -- `cap = ρ² m Q`
  have hcap : (m : ℝ) ^ (-σ + ε) / bigLambda G y = ρ ^ 2 * (m * Q) := by
    have h1 : (m : ℝ) ^ (-1 + 2 * ε) * (m * Q) = (m : ℝ) ^ (-σ + ε) := by
      rw [hQdef, ← mul_assoc, ← Real.rpow_add_one hmr.ne', ← Real.rpow_add hmr]; congr 1; ring
    rw [hρ2, mul_assoc, h1, div_eq_inv_mul]
  rw [hcap] at hsum
  set r₀ := ρ / (9 * κ ^ 2) with hr₀
  have hr₀pos : 0 < r₀ := by positivity
  -- `|J| ≤ 162 κ⁴ m Q`
  have hJcard : (J.card : ℝ) ≤ 162 * κ ^ 4 * (m * Q) := by
    have h1 : (J.card : ℝ) * r₀ ^ 2 ≤ 2 * (ρ ^ 2 * (m * Q)) := by
      calc (J.card : ℝ) * r₀ ^ 2 = ∑ _j ∈ J, r₀ ^ 2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ J, φ j ^ 2 := sum_le_sum fun j hj => by
            rw [← sq_abs (φ j)]; exact pow_le_pow_left₀ hr₀pos.le (hin j hj).le 2
        _ ≤ _ := hsum
    rw [hr₀, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)] at h1
    have hρ2pos : 0 < ρ ^ 2 := by positivity
    nlinarith
  -- `Σ_J |φ_j| ≤ 18 κ² ρ m Q`
  have hJsum : ∑ k ∈ J, |φ k| ≤ 18 * κ ^ 2 * ρ * (m * Q) := by
    have h1 : ∀ k ∈ J, |φ k| ≤ φ k ^ 2 / r₀ := fun k hk => by
      rw [le_div_iff₀ hr₀pos, ← sq_abs (φ k), sq]
      exact mul_le_mul_of_nonneg_left (hin k hk).le (abs_nonneg _)
    calc ∑ k ∈ J, |φ k| ≤ ∑ k ∈ J, φ k ^ 2 / r₀ := sum_le_sum h1
      _ = (∑ k ∈ J, φ k ^ 2) / r₀ := by rw [sum_div]
      _ ≤ 2 * (ρ ^ 2 * (m * Q)) / r₀ := div_le_div_of_nonneg_right hsum hr₀pos.le
      _ = 18 * κ ^ 2 * ρ * (m * Q) := by rw [hr₀]; field_simp; ring
  -- the coordinates outside `J` are small
  have hsmall : ∀ j, j ∉ J → |(T *ᵥ φ) j| < Real.pi / 2 := fun j hj => by
    have hterm : ∀ k, |T j k| * |φ k| ≤ |T j k| * (4 / 3 * ρ) + (if k ∈ J then K / m * |φ k| else 0) := fun k => by
      by_cases hk : k ∈ J
      · have hjk : j ≠ k := fun h => hj (h ▸ hk)
        have hT' : |T j k| ≤ K / m := by simpa [hjk] using hT.near j k
        simp only [hk, ↓reduceIte]
        have : 0 ≤ |T j k| * (4 / 3 * ρ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hT' (abs_nonneg (φ k))]
      · simp only [hk, ↓reduceIte, add_zero]
        exact mul_le_mul_of_nonneg_left (hout k hk) (abs_nonneg _)
    have hsum' : ∑ k, (if k ∈ J then K / m * |φ k| else 0) = K / m * ∑ k ∈ J, |φ k| := by
      rw [← sum_filter, mul_sum]; simp
    calc |(T *ᵥ φ) j| = |∑ k, T j k * φ k| := rfl
      _ ≤ ∑ k, |T j k| * |φ k| := (abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
      _ ≤ ∑ k, (|T j k| * (4 / 3 * ρ) + (if k ∈ J then K / m * |φ k| else 0)) := sum_le_sum fun k _ => hterm k
      _ = (∑ k, |T j k|) * (4 / 3 * ρ) + K / m * ∑ k ∈ J, |φ k| := by rw [sum_add_distrib, ← sum_mul, hsum']
      _ ≤ K * (4 / 3 * ρ) + K / m * (18 * κ ^ 2 * ρ * (m * Q)) := by
          gcongr
          exact hT.row j
      _ = K * ρ * (4 / 3 + 18 * κ ^ 2 * Q) := by field_simp
      _ ≤ K * ρ * 3 := by
          gcongr
          have : 18 * κ ^ 2 * Q ≤ 18 * κ ^ 2 * (1 / (648 * κ ^ 4)) := by gcongr
          have h2 : 18 * κ ^ 2 * (1 / (648 * κ ^ 4)) ≤ 1 := by
            rw [mul_one_div, div_le_one (by positivity)]; nlinarith [pow_le_pow_left₀ zero_le_one hκ 2]
          linarith
      _ < Real.pi / 2 := by
          have h1 : K * ρ * 3 ≤ |K| * (1 / (3 * |K| + 1)) * 3 := by
            rw [abs_of_nonneg hK0]; gcongr
            simpa [abs_of_nonneg hK0] using hρle
          have h2 : |K| * (1 / (3 * |K| + 1)) * 3 < 1 := by
            rw [mul_one_div, div_mul_eq_mul_div, div_lt_one (by positivity)]; linarith
          linarith [Real.pi_gt_three]
  -- more than half the coordinates have `cos > 0`
  have hJ2 : 2 * J.card < m := by
    have h1 : 162 * κ ^ 4 * (m * Q) ≤ (m : ℝ) / 4 := by
      calc 162 * κ ^ 4 * (m * Q) ≤ 162 * κ ^ 4 * (m * (1 / (648 * κ ^ 4))) := by gcongr
        _ = (m : ℝ) / 4 := by field_simp; ring
    have h2 : (2 * J.card : ℝ) < m := by linarith
    exact_mod_cast h2
  have hsubset : Jᶜ ⊆ univ.filter fun j => 0 < Real.cos ((T *ᵥ φ) j) := fun j hj => by
    simp only [mem_compl] at hj
    simp only [mem_filter, mem_univ, true_and]
    exact Real.cos_pos_of_mem_Ioo (abs_lt.mp (hsmall j hj))
  have hcount : m < 2 * (univ.filter fun j => 0 < Real.cos ((T *ᵥ φ) j)).card := by
    have h1 := card_le_card hsubset
    rw [card_compl, Fintype.card_fin] at h1
    omega
  simp [Fstar, hcount]

/-- **[IM] Corollary `Ibound`** (§4.3, from Lemmas `redistribution`, `fewcumulants`, `cumdifference` and `boring`):
under Assumptions `assumeoutside`, `|I(φ_J)| = O(e^{−|J| Ω(m^ε)}) |A|^{1/2} |J₀|`, `|A|^{1/2} = |det T|^{−1}`.
The base point must lie in `B + U(ρ/3)` (as the tiles of `MishaMagic` do): [IM]'s proof uses `|z_j| ≤ π + O(ρ)`
for `z = Tw`, and without it `w = (2π/t₁₁) e₁` (so `Tw ≈ 2πe₁`) would give no decay. -/
theorem ibound (κ : ℝ) (hκ : 1 ≤ κ) (K : ℝ) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∃ c > 0, ∃ C' : ℝ,
    ∀ m ≥ m₀, ∀ (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ), IMCore 2 a b σ B C G y β →
      ∀ T, GoodT (Qw G β) (bigLambda G y * m) K T →
        ∀ (J : Finset (Fin m)) (lo hi w : Fin m → ℝ), 1 ≤ J.card →
          (∀ j, j ∉ J → -(4 / 3 * rho G y ε) ≤ lo j ∧ lo j ≤ -(rho G y ε / 3) ∧ rho G y ε / 3 ≤ hi j ∧
            hi j ≤ 4 / 3 * rho G y ε) →
          (∃ x ∈ cellB (Mlat T), ∀ j, |w j - x j| ≤ rho G y ε / 3) →
          (∀ j, j ∉ J → w j = 0) → (∀ j ∈ J, rho G y ε / (9 * κ ^ 2) < |w j|) →
          ∑ j ∈ J, w j ^ 2 ≤ 2 * ((m : ℝ) ^ (-σ + ε) / bigLambda G y) →
            ‖sliceInt (fun φ => FourierAux.Fbeta G y β (T *ᵥ φ)) J lo hi w‖ ≤
              C' * Real.exp (-(c * J.card * (m : ℝ) ^ ε)) * (|T.det|⁻¹ * ‖J0 G y β T (rho G y ε)‖) := by
  sorry

end Leaves

/-- The tile sum of `MishaMagic` is `O(m^{−p})`: `Σ_{j=1}^m (2κm)^j C e^{−cjm^ε} ≤ m^{−p}` for large `m`. -/
theorem tiles_sum_small (κ C c ε p : ℝ) (hc : 0 < c) (hε : 0 < ε) : ∃ m₀ : ℕ, ∀ m ≥ m₀,
    ∑ j ∈ Icc 1 m, (2 * κ * m) ^ j * (C * Real.exp (-(c * j * (m : ℝ) ^ ε))) ≤ (m : ℝ) ^ (-p) := by
  set δ := 1 / (4 * (|C| + 1) * (|κ| + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨m₀, hm₀⟩ := eventually_rpow_mul_exp_le (1 + |p|) hc hε hδpos
  refine ⟨max m₀ 1, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmr : (0 : ℝ) < m := by linarith
  set E := Real.exp (-(c * (m : ℝ) ^ ε)) with hEdef
  have hE : 0 < E := Real.exp_pos _
  have hA := hm₀ m (by omega)
  have hmp : (m : ℝ) ^ (1 + |p|) = m * (m : ℝ) ^ |p| := by rw [Real.rpow_add hmr, Real.rpow_one]
  have hmE : (m : ℝ) * E ≤ δ * (m : ℝ) ^ (-|p|) := by
    rw [Real.rpow_neg hmr.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (m : ℝ) * E * (m : ℝ) ^ |p| = (m : ℝ) ^ (1 + |p|) * E := by rw [hmp]; ring
      _ ≤ δ := hA
  have hm_le : (m : ℝ) ^ (-|p|) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith [abs_nonneg p])
  set q := 2 * |κ| * m * E with hqdef
  have hq0 : 0 ≤ q := by positivity
  have hδκ : 2 * |κ| * δ ≤ 1 / 2 := by
    rw [hδ, mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg C, abs_nonneg κ, mul_nonneg (abs_nonneg C) (abs_nonneg κ)]
  have hq : q ≤ 1 / 2 := by
    calc q = 2 * |κ| * (m * E) := by rw [hqdef]; ring
      _ ≤ 2 * |κ| * (δ * (m : ℝ) ^ (-|p|)) := mul_le_mul_of_nonneg_left hmE (by positivity)
      _ ≤ 2 * |κ| * (δ * 1) := by gcongr
      _ ≤ 1 / 2 := by linarith
  have hterm : ∀ j : ℕ, (2 * κ * m) ^ j * (C * Real.exp (-(c * j * (m : ℝ) ^ ε))) ≤ |C| * q ^ j := fun j => by
    have hexp : Real.exp (-(c * j * (m : ℝ) ^ ε)) = E ^ j := by
      rw [hEdef, ← Real.exp_natCast_mul]; congr 1; ring
    calc _ ≤ |(2 * κ * m) ^ j * (C * Real.exp (-(c * j * (m : ℝ) ^ ε)))| := le_abs_self _
      _ = |C| * q ^ j := by
        rw [hexp, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hE, hqdef, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hmr]
        ring
  have hgeo : ∑ j ∈ Icc 1 m, q ^ j ≤ 2 * q := by
    have h1 : ∀ j ∈ Icc 1 m, q ^ j ≤ q * (1 / 2 : ℝ) ^ (j - 1) := fun j hj => by
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      rw [show q ^ j = q * q ^ (j - 1) by rw [← pow_succ']; congr 1; omega]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq _) hq0
    have h2 : ∑ j ∈ Icc 1 m, (1 / 2 : ℝ) ^ (j - 1) = ∑ i ∈ range m, (1 / 2 : ℝ) ^ i := by
      rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, sum_Ico_eq_sum_range]
      refine sum_congr (by simp) fun i _ => ?_
      congr 1; omega
    calc ∑ j ∈ Icc 1 m, q ^ j ≤ ∑ j ∈ Icc 1 m, q * (1 / 2 : ℝ) ^ (j - 1) := sum_le_sum h1
      _ = q * ∑ i ∈ range m, (1 / 2 : ℝ) ^ i := by rw [← mul_sum, h2]
      _ ≤ q * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le m) hq0
      _ = 2 * q := by ring
  have hCκ : 4 * |C| * |κ| * δ ≤ 1 := by
    rw [hδ, mul_one_div, div_le_one (by positivity)]
    nlinarith [abs_nonneg C, abs_nonneg κ, mul_nonneg (abs_nonneg C) (abs_nonneg κ)]
  calc ∑ j ∈ Icc 1 m, (2 * κ * m) ^ j * (C * Real.exp (-(c * j * (m : ℝ) ^ ε)))
      ≤ ∑ j ∈ Icc 1 m, |C| * q ^ j := sum_le_sum fun j _ => hterm j
    _ = |C| * ∑ j ∈ Icc 1 m, q ^ j := by rw [mul_sum]
    _ ≤ |C| * (2 * q) := mul_le_mul_of_nonneg_left hgeo (abs_nonneg _)
    _ = 4 * |C| * |κ| * (m * E) := by rw [hqdef]; ring
    _ ≤ 4 * |C| * |κ| * (δ * (m : ℝ) ^ (-|p|)) := mul_le_mul_of_nonneg_left hmE (by positivity)
    _ = (4 * |C| * |κ| * δ) * (m : ℝ) ^ (-|p|) := by ring
    _ ≤ 1 * (m : ℝ) ^ (-|p|) := mul_le_mul_of_nonneg_right hCκ (by positivity)
    _ ≤ (m : ℝ) ^ (-p) := by
        rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith [le_abs_self p])


/-! ### Glue: change of variables, `F*`, the cell, `(S_property)` -/

/-- **Change of variables** `θ = Tφ`: `∫_{T⁻¹S} g(Tφ) dφ = |det T|⁻¹ ∫_S g`. -/
theorem setIntegral_comp_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.det ≠ 0) {S : Set (Fin m → ℝ)} (hS : MeasurableSet S)
    {g : (Fin m → ℝ) → E} (hg : AEStronglyMeasurable g) :
    ∫ φ in (fun φ => T *ᵥ φ) ⁻¹' S, g (T *ᵥ φ) = |T.det|⁻¹ • ∫ θ in S, g θ := by
  have hf : Measurable fun φ : Fin m → ℝ => T *ᵥ φ :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hmap : Measure.map (fun φ : Fin m → ℝ => T *ᵥ φ) volume = ENNReal.ofReal |T.det⁻¹| • volume :=
    Real.map_matrix_volume_pi_eq_smul_volume_pi hT
  rw [← setIntegral_map hS (by rw [hmap]; exact hg.smul_measure _) hf.aemeasurable, hmap, Measure.restrict_smul,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv]

theorem norm_Fbeta_le_one (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) :
    ‖FourierAux.Fbeta G y β θ‖ ≤ 1 := by
  unfold FourierAux.Fbeta
  rw [norm_mul, norm_prod]
  have h2 : ‖Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * θ j))‖ = 1 := by
    have : -(Complex.I * ∑ j, (y j : ℂ) * θ j) = ((-(∑ j, (y j : ℝ) * θ j) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [h2, mul_one]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun q _ => ?_
  have hl := lam_mem β q.1 q.2
  have h := ElemAux.norm_factor_le hl.1.le hl.2.le (θ q.1 + θ q.2)
  have hc : (Complex.I * (↑(θ q.1) + ↑(θ q.2)) : ℂ) = Complex.I * ((θ q.1 + θ q.2 : ℝ) : ℂ) := by push_cast; ring
  rw [hc]
  refine h.trans (Real.exp_le_one_iff.mpr ?_)
  have := Real.cos_le_one (θ q.1 + θ q.2)
  have : 0 ≤ lam β q.1 q.2 * (1 - lam β q.1 q.2) := mul_nonneg hl.1.le (by linarith [hl.2])
  nlinarith

theorem norm_Fstar_le (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) :
    ‖Fstar G y β θ‖ ≤ ‖FourierAux.Fbeta G y β θ‖ := by
  unfold Fstar; split_ifs <;> simp

theorem measurable_Fstar (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) : Measurable (Fstar G y β) := by
  have hc : Measurable fun θ : Fin m → ℝ => (univ.filter fun j => 0 < Real.cos (θ j)).card :=
    measurable_card_filter _ fun j => measurableSet_lt measurable_const (by fun_prop)
  exact Measurable.ite (hc (MeasurableSet.of_discrete (s := {k : ℕ | m < 2 * k})))
    (continuous_Fbeta G y β).measurable measurable_const

theorem Fbeta_add_two_pi (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) (k : Fin m → ℤ) :
    FourierAux.Fbeta G y β (θ + fun j => (k j : ℝ) * (2 * Real.pi)) = FourierAux.Fbeta G y β θ := by
  have h1 : ∀ q : Fin m × Fin m, Complex.exp (Complex.I * ((((θ + fun j => (k j : ℝ) * (2 * Real.pi)) q.1 : ℝ) : ℂ) +
      (((θ + fun j => (k j : ℝ) * (2 * Real.pi)) q.2 : ℝ) : ℂ))) = Complex.exp (Complex.I * ((θ q.1 : ℂ) + θ q.2)) := by
    intro q
    have : Complex.I * ((((θ + fun j => (k j : ℝ) * (2 * Real.pi)) q.1 : ℝ) : ℂ) +
        (((θ + fun j => (k j : ℝ) * (2 * Real.pi)) q.2 : ℝ) : ℂ)) =
        Complex.I * ((θ q.1 : ℂ) + θ q.2) + ((k q.1 + k q.2 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [Pi.add_apply]; push_cast; ring
    rw [this, Complex.exp_periodic.int_mul _ _]
  have h2 : Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * (((θ + fun j => (k j : ℝ) * (2 * Real.pi)) j : ℝ) : ℂ))) =
      Complex.exp (-(Complex.I * ∑ j, (y j : ℂ) * θ j)) := by
    have : -(Complex.I * ∑ j, (y j : ℂ) * (((θ + fun j => (k j : ℝ) * (2 * Real.pi)) j : ℝ) : ℂ)) =
        -(Complex.I * ∑ j, (y j : ℂ) * θ j) + ((-∑ j, (y j : ℤ) * k j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [Pi.add_apply]; push_cast
      rw [mul_sum, mul_sum, neg_mul, sum_mul, ← sum_neg_distrib, ← sum_neg_distrib, ← sum_neg_distrib,
        ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_; ring
    rw [this, Complex.exp_periodic.int_mul _ _]
  simp only [FourierAux.Fbeta, h1, h2]

theorem Fstar_add_two_pi (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) (θ : Fin m → ℝ) (k : Fin m → ℤ) :
    Fstar G y β (θ + fun j => (k j : ℝ) * (2 * Real.pi)) = Fstar G y β θ := by
  unfold Fstar
  have hcos : ∀ j, Real.cos ((θ + fun j => (k j : ℝ) * (2 * Real.pi)) j) = Real.cos (θ j) := fun j => by
    simp only [Pi.add_apply]; exact Real.cos_add_int_mul_two_pi _ _
  simp only [hcos, Fbeta_add_two_pi]

/-- `(−π, π]^m`. -/
noncomputable def boxIoc (m : ℕ) : Set (Fin m → ℝ) := Set.univ.pi fun _ => Set.Ioc (-Real.pi) Real.pi

/-- The cell of `M = 2πT⁻¹` is `T⁻¹(−π, π]^m`. -/
theorem cellB_Mlat {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.det ≠ 0) :
    cellB (Mlat T) = (fun φ => T *ᵥ φ) ⁻¹' boxIoc m := by
  have h2π : 0 < 2 * Real.pi := by positivity
  ext φ
  simp only [cellB, boxIoc, Mlat_inv hT, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    true_implies, Set.mem_Ioc, smul_mulVec, Pi.smul_apply, smul_eq_mul]
  refine forall_congr' fun j => ?_
  rw [inv_mul_eq_div, lt_div_iff₀ h2π, div_le_iff₀ h2π]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem Ucube_eq {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.det ≠ 0) (ρ : ℝ) :
    Ucube m ρ = (fun φ => T *ᵥ φ) ⁻¹' B0 T ρ := by
  ext φ
  simp only [Ucube, B0, Set.mem_ofPred_eq, Set.mem_preimage, mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT), one_mulVec]

theorem measurable_sqOut (t : ℝ) : Measurable (sqOut t : (Fin m → ℝ) → ℝ) := by
  unfold sqOut
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

theorem measurableSet_Bphi (r cap : ℝ) : MeasurableSet (Bphi m r cap) :=
  measurableSet_le (measurable_sqOut r) measurable_const

theorem measurableSet_Btheta (t cap : ℝ) : MeasurableSet (Btheta m t cap) :=
  measurableSet_box.inter (measurableSet_le (measurable_sqOut t) measurable_const)

theorem measurableSet_BthetaPi (t cap : ℝ) : MeasurableSet (BthetaPi m t cap) := by
  have h : Measurable fun θ : Fin m → ℝ => fun j => Real.pi - |θ j| := by fun_prop
  exact measurableSet_box.inter (measurableSet_le ((measurable_sqOut t).comp h) measurable_const)

theorem measurableSet_boxIoc : MeasurableSet (boxIoc m) := MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem measurableSet_B0 (T : Matrix (Fin m) (Fin m) ℝ) (ρ : ℝ) : MeasurableSet (B0 T ρ) := by
  have : B0 T ρ = ⋂ j, {θ | |(T⁻¹ *ᵥ θ) j| ≤ ρ} := by ext θ; simp [B0]
  rw [this]
  exact MeasurableSet.iInter fun j => measurableSet_le (by fun_prop) measurable_const

theorem boxIoc_subset_box : boxIoc m ⊆ FourierAux.box :=
  Set.pi_mono fun _ _ => Set.Ioc_subset_Icc_self

/-- **(S_property)** for `B_abs = B − 𝓑_φ` with `ζ = 9 m^{−σ−ε}`: on `𝓑_φ`,
`Σ_{|x_j| > ρ/3} |x_j| ≤ (3/ρ) Σ_{|x_j| > ρ/(18κ²)} x_j² ≤ 3 m^{−σ+ε}/(Λρ) = ζmρ/3`, as `ρ² = Λ^{−1} m^{−1+2ε}`. -/
theorem s_property {Λ σ ε κ : ℝ} (hΛ : 0 < Λ) (hm : 0 < m) (hκ : 1 ≤ κ) {x : Fin m → ℝ}
    (hx : x ∈ Bphi m (Λ ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-(1 : ℝ) / 2 + ε) / (18 * κ ^ 2))
      ((m : ℝ) ^ (-σ + ε) / Λ)) :
    (∑ j, if Λ ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-(1 : ℝ) / 2 + ε) / 3 < |x j| then |x j| else 0) ≤
      9 * (m : ℝ) ^ (-σ - ε) * m * (Λ ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-(1 : ℝ) / 2 + ε)) / 3 := by
  set ρ := Λ ^ (-(1 : ℝ) / 2) * (m : ℝ) ^ (-(1 : ℝ) / 2 + ε) with hρdef
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hρ : 0 < ρ := mul_pos (Real.rpow_pos_of_pos hΛ _) (Real.rpow_pos_of_pos hmr _)
  have hκ2 : ρ / (18 * κ ^ 2) ≤ ρ / 3 := by
    apply div_le_div_of_nonneg_left hρ.le (by norm_num)
    nlinarith
  have hterm : ∀ j, (if ρ / 3 < |x j| then |x j| else 0) ≤
      3 / ρ * (if ρ / (18 * κ ^ 2) < |x j| then x j ^ 2 else 0) := fun j => by
    split_ifs with h1 h2
    · rw [div_mul_eq_mul_div, le_div_iff₀ hρ, ← sq_abs]
      nlinarith [abs_nonneg (x j)]
    · exact absurd (lt_of_le_of_lt hκ2 h1) h2
    · positivity
    · simp
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ univ) => hterm j
  rw [← mul_sum] at hsum
  have hx' : sqOut (ρ / (18 * κ ^ 2)) x ≤ (m : ℝ) ^ (-σ + ε) / Λ := hx
  unfold sqOut at hx'
  have hρ2 : ρ ^ 2 = Λ⁻¹ * (m : ℝ) ^ (-1 + 2 * ε) := by
    have a1 : (Λ ^ (-(1 : ℝ) / 2)) ^ 2 = Λ⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ.le, ← Real.rpow_neg_one]; norm_num
    have a2 : ((m : ℝ) ^ (-(1 : ℝ) / 2 + ε)) ^ 2 = (m : ℝ) ^ (-1 + 2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hmr.le]; congr 1; push_cast; ring
    rw [hρdef, mul_pow, a1, a2]
  have e1 : (m : ℝ) ^ (-σ + ε) = (m : ℝ) ^ (-σ - ε) * m * (m : ℝ) ^ (-1 + 2 * ε) := by
    rw [show (m : ℝ) ^ (-σ - ε) * m * (m : ℝ) ^ (-1 + 2 * ε) = (m : ℝ) ^ ((-σ - ε) + 1 + (-1 + 2 * ε)) by
      rw [Real.rpow_add hmr (-σ - ε + 1), Real.rpow_add hmr (-σ - ε) 1, Real.rpow_one]]
    congr 1; ring
  have e2 : (m : ℝ) ^ (-1 + 2 * ε) = Λ * ρ ^ 2 := by rw [hρ2]; field_simp
  have hkey : 3 / ρ * ((m : ℝ) ^ (-σ + ε) / Λ) = 9 * (m : ℝ) ^ (-σ - ε) * m * ρ / 3 := by
    rw [e1, e2]; field_simp; ring
  calc _ ≤ 3 / ρ * ∑ j, (if ρ / (18 * κ ^ 2) < |x j| then x j ^ 2 else 0) := hsum
    _ ≤ 3 / ρ * ((m : ℝ) ^ (-σ + ε) / Λ) := mul_le_mul_of_nonneg_left hx' (by positivity)
    _ = _ := hkey


theorem integrableOn_norm_Fstar (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) :
    IntegrableOn (fun θ => ‖Fstar G y β θ‖) FourierAux.box :=
  (integrableOn_Fbeta G y β).norm.mono' (measurable_Fstar G y β).norm.aestronglyMeasurable
    (ae_of_all _ fun θ => by rw [norm_norm]; exact norm_Fstar_le G y β θ)

theorem integrableOn_Fstar (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) :
    IntegrableOn (Fstar G y β) FourierAux.box :=
  (integrableOn_Fbeta G y β).norm.mono' (measurable_Fstar G y β).aestronglyMeasurable
    (ae_of_all _ fun θ => norm_Fstar_le G y β θ)

theorem box_ae_eq : (boxIoc m : Set (Fin m → ℝ)) =ᵐ[volume] FourierAux.box := by
  have h := Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : Fin m => (volume : Measure ℝ))
    (f := fun _ => -Real.pi) (g := fun _ => Real.pi)
  rw [← Set.pi_univ_Icc] at h
  rw [volume_pi]
  exact h

/-- `∫_{[−π, π]^m} F* = ∫_{N₀} F_β`: on the box `cos θ_j > 0 ↔ |θ_j| < π/2`. -/
theorem integral_box_Fstar (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) :
    ∫ θ in FourierAux.box, Fstar G y β θ = ∫ t in N0 m, FourierAux.Fbeta G y β t := by
  have hcnt : ∀ θ : Fin m → ℝ, θ ∈ FourierAux.box →
      (univ.filter fun j => 0 < Real.cos (θ j)).card = cnt0 θ := fun θ hθ => by
    unfold cnt0
    congr 1
    refine filter_congr fun j _ => cos_pos_iff_abs ?_
    have := hθ j (Set.mem_univ _)
    exact abs_le.mpr ⟨this.1, this.2⟩
  have hS : MeasurableSet {θ : Fin m → ℝ | m < 2 * cnt0 θ} :=
    measurable_cnt0 (MeasurableSet.of_discrete (s := {k : ℕ | m < 2 * k}))
  rw [setIntegral_congr_fun measurableSet_box (g := {θ : Fin m → ℝ | m < 2 * cnt0 θ}.indicator
    (FourierAux.Fbeta G y β)) fun θ hθ => ?_, setIntegral_indicator hS]
  · rfl
  · simp only [Fstar, hcnt θ hθ, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> rfl

/-- **The identity behind `near0`**: if `𝓑₀ ⊆ {|θ_j| < π/2 ∀ j}`, then
`∫_{N₀} F_β − J₀ = |det T| ∫_{B − U(ρ)} F*(Tφ) dφ`, `B = T⁻¹(−π, π]^m` the cell of `M = 2πT⁻¹`. -/
theorem near0_eq (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.det ≠ 0)
    {ρ : ℝ} (hm : 0 < m) (hB0 : ∀ θ ∈ B0 T ρ, ∀ j, |θ j| < Real.pi / 2) :
    (∫ t in N0 m, FourierAux.Fbeta G y β t) - J0 G y β T ρ =
      |T.det| • ∫ φ in cellB (Mlat T) \ Ucube m ρ, Fstar G y β (T *ᵥ φ) := by
  have hpre : cellB (Mlat T) \ Ucube m ρ = (fun φ => T *ᵥ φ) ⁻¹' (boxIoc m \ B0 T ρ) := by
    rw [cellB_Mlat hT, Ucube_eq hT]; rfl
  rw [hpre, setIntegral_comp_mulVec hT (measurableSet_boxIoc.diff (measurableSet_B0 T ρ))
      (measurable_Fstar G y β).aestronglyMeasurable, smul_smul, mul_inv_cancel₀ (abs_ne_zero.mpr hT), one_smul,
    setIntegral_congr_set (box_ae_eq.diff Filter.EventuallyEqSet.rfl)]
  have hB0box : B0 T ρ ⊆ FourierAux.box := fun θ hθ => by
    simp only [FourierAux.box, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro j
    have := hB0 θ hθ j
    constructor <;> linarith [abs_lt.mp (this.trans (by linarith [Real.pi_pos] : Real.pi / 2 < Real.pi))]
  have hsplit := integral_inter_add_sdiff (measurableSet_B0 T ρ) (integrableOn_Fstar G y β)
  rw [Set.inter_eq_right.mpr hB0box] at hsplit
  have hbox := integral_box_Fstar G y β
  -- `∫_{𝓑₀} F* = J₀`
  have hJ : ∫ θ in B0 T ρ, Fstar G y β θ = J0 G y β T ρ := by
    refine setIntegral_congr_fun (measurableSet_B0 T ρ) fun θ hθ => ?_
    have hall : (univ.filter fun j => 0 < Real.cos (θ j)) = univ :=
      filter_true_of_mem fun j _ => (cos_pos_iff_abs (abs_le.mpr (by
        have := hB0box hθ j (Set.mem_univ _); exact ⟨this.1, this.2⟩))).mpr (hB0 θ hθ j)
    simp only [Fstar, hall, card_univ, Fintype.card_fin]
    simp [show m < 2 * m by omega]
  rw [← hbox, ← hJ, ← hsplit]; ring

/-- **`∫_{B_abs} |H|` is small** (`B_abs = B − 𝓑_φ`): by `goodplaces` (c) `T(B − 𝓑_φ)` misses `𝓑_θ(η)`, and `F*`
vanishes on `𝓑_θ^π(η)`, so `|det T| ∫_{B_abs} |F*∘T| ≤ ∫_{box − 𝓑_θ − 𝓑_θ^π} |F_β|`. -/
theorem babs_bound (G : Host m) (y : Fin m → ℕ) (β : Fin m → ℝ) {T : Matrix (Fin m) (Fin m) ℝ} (hT : T.det ≠ 0)
    {r cap t capθ : ℝ} (hc : ∀ θ ∈ Btheta m t capθ, T⁻¹ *ᵥ θ ∈ Bphi m r cap)
    (hpi : ∀ θ ∈ BthetaPi m t capθ, Fstar G y β θ = 0) :
    |T.det| * ∫ φ in cellB (Mlat T) \ Bphi m r cap, ‖Fstar G y β (T *ᵥ φ)‖ ≤
      ∫ θ in FourierAux.box \ (Btheta m t capθ ∪ BthetaPi m t capθ), ‖FourierAux.Fbeta G y β θ‖ := by
  have hTi : Measurable fun θ : Fin m → ℝ => T⁻¹ *ᵥ θ :=
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  set S' := boxIoc m ∩ (fun θ => T⁻¹ *ᵥ θ) ⁻¹' (Bphi m r cap)ᶜ with hS'
  have hS'meas : MeasurableSet S' := measurableSet_boxIoc.inter ((measurableSet_Bphi r cap).compl.preimage hTi)
  have hpre : cellB (Mlat T) \ Bphi m r cap = (fun φ => T *ᵥ φ) ⁻¹' S' := by
    rw [cellB_Mlat hT]
    ext φ
    simp only [hS', Set.mem_sdiff, Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT), one_mulVec]
  rw [hpre, setIntegral_comp_mulVec hT hS'meas (measurable_Fstar G y β).norm.aestronglyMeasurable, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hT), one_mul]
  set D := FourierAux.box \ (Btheta m t capθ ∪ BthetaPi m t capθ) with hD
  have hDmeas : MeasurableSet D :=
    measurableSet_box.diff ((measurableSet_Btheta _ _).union (measurableSet_BthetaPi _ _))
  have hIF : IntegrableOn (fun θ => ‖FourierAux.Fbeta G y β θ‖) FourierAux.box := (integrableOn_Fbeta G y β).norm
  have hS'box : S' ⊆ FourierAux.box := fun θ hθ => boxIoc_subset_box hθ.1
  calc ∫ θ in S', ‖Fstar G y β θ‖ ≤ ∫ θ in S', D.indicator (fun θ => ‖FourierAux.Fbeta G y β θ‖) θ := by
        refine setIntegral_mono_on ((integrableOn_norm_Fstar G y β).mono_set hS'box)
          ((hIF.indicator hDmeas).mono_set hS'box) hS'meas fun θ hθ => ?_
        have hθbox := hS'box hθ
        have hnot : θ ∉ Btheta m t capθ := fun h => hθ.2 (hc θ h)
        by_cases hp : θ ∈ BthetaPi m t capθ
        · rw [hpi θ hp, norm_zero]; exact Set.indicator_nonneg (fun _ _ => norm_nonneg _) _
        · rw [Set.indicator_of_mem (show θ ∈ D from ⟨hθbox, fun h => h.elim hnot hp⟩)]
          exact norm_Fstar_le G y β θ
    _ ≤ ∫ θ in FourierAux.box, D.indicator (fun θ => ‖FourierAux.Fbeta G y β θ‖) θ :=
        setIntegral_mono_set (hIF.indicator hDmeas)
          (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => norm_nonneg _) _)
          (Filter.Eventually.of_forall hS'box)
    _ = ∫ θ in D, ‖FourierAux.Fbeta G y β θ‖ := by
        rw [setIntegral_indicator hDmeas, Set.inter_eq_right.mpr Set.sdiff_subset]


theorem B0_abs_le {Q : Matrix (Fin m) (Fin m) ℝ} {s K ρ : ℝ} {T : Matrix (Fin m) (Fin m) ℝ} (hT : GoodT Q s K T)
    (hρ : 0 ≤ ρ) {θ : Fin m → ℝ} (hθ : θ ∈ B0 T ρ) (j : Fin m) : |θ j| ≤ K * ρ := by
  have hdet := det_ne_of_goodT hT
  have hθ' : θ = T *ᵥ (T⁻¹ *ᵥ θ) := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mulVec]
  rw [hθ']
  show |∑ k, T j k * (T⁻¹ *ᵥ θ) k| ≤ K * ρ
  calc |∑ k, T j k * (T⁻¹ *ᵥ θ) k| ≤ ∑ k, |T j k| * ρ :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hθ k) (abs_nonneg _))
    _ = (∑ k, |T j k|) * ρ := by rw [sum_mul]
    _ ≤ K * ρ := mul_le_mul_of_nonneg_right (hT.row j) hρ

theorem measurableSet_cellB (M : Matrix (Fin m) (Fin m) ℝ) : MeasurableSet (cellB M) := by
  have : cellB M = (fun x => M⁻¹ *ᵥ x) ⁻¹' Set.univ.pi (fun _ => Set.Ioc (-(1 / 2 : ℝ)) (1 / 2)) := by
    ext x; simp [cellB]
  rw [this]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioc).preimage
    (Continuous.matrix_mulVec continuous_const continuous_id).measurable

/-- **`near0`** from [IM] Theorem `MishaMagic` (Appendix B), Corollary `Ibound`, Lemma `goodplaces` (b, c), and the
glue above: `|∫_{N₀} F_β − J₀| = |det T| |∫_{B − U(ρ)} F*∘T| ≤ |det T| ∫_{B_abs} |F*∘T| + Σ_j (2κm)^j L(j)`, with
`L(j) = C e^{−cjm^ε} |det T|^{−1} |J₀|`. -/
theorem near0_proof (p : ℕ) (a b σ B C : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) (hC : 0 < C) :
    BoxEv p a b σ B C fun {m} G y β T ε e =>
      ‖(∫ t in N0 m, FourierAux.Fbeta G y β t) - J0 G y β T (rho G y ε)‖ ≤ e * ‖J0 G y β T (rho G y ε)‖ := by
  intro K
  obtain ⟨κ, hκ, m₁, hM⟩ := mprop_goodT a b σ B C hσ0 hσ1 hB hC K
  obtain ⟨ζs, hζs, ρs, hρs, hMM⟩ := mishaMagic κ hκ
  have hκpos : 0 < κ := by linarith
  have hc₀ : (0 : ℝ) < 1 / (18 * κ ^ 2) := by positivity
  obtain ⟨η, hη, hGPc⟩ := goodplaces_c a b σ B C hσ0 hσ1 hB hC K (1 / (18 * κ ^ 2)) hc₀
  obtain ⟨bb, hbb, hGPb⟩ := goodplaces_b p a b σ B C hσ0 hσ1 hB hC η hη
  obtain ⟨ε₁, hε₁, hGPb'⟩ := hGPb bb le_rfl K
  obtain ⟨ε₂, hε₂, hGPc'⟩ := hGPc bb hbb
  obtain ⟨ε₃, hε₃, hpi⟩ := fstar_pi a b σ B C hσ0 hσ1 hB hC η hη bb
  obtain ⟨ε₄, hε₄, hts⟩ := tile_sum a b σ B C hσ0 hσ1 hB hC κ hκ K
  obtain ⟨ε₅, hε₅, hft⟩ := fstar_tile a b σ B C hσ0 hσ1 hB hC κ hκ K
  obtain ⟨ε₆, hε₆, hib⟩ := ibound a b σ B C hσ0 hσ1 hB hC κ hκ K
  obtain ⟨ε₇, hε₇, hrs⟩ := rho_small a b σ B C hσ0 hσ1 hB hC (min ρs (1 / (|K| + 1)))
    (lt_min hρs (by positivity))
  refine ⟨min (min (min ε₁ ε₂) (min ε₃ ε₄)) (min (min ε₅ ε₆) ε₇),
    lt_min (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄)) (lt_min (lt_min hε₅ hε₆) hε₇), fun ε hε hεle => ?_⟩
  simp only [le_min_iff] at hεle
  obtain ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨⟨h5, h6⟩, h7⟩⟩ := hεle
  obtain ⟨m₂, c₂, hGPb''⟩ := hGPb' ε hε h1
  obtain ⟨m₃, hGPc''⟩ := hGPc' ε hε h2
  obtain ⟨m₄, hpi'⟩ := hpi ε hε h3
  obtain ⟨m₅, hts'⟩ := hts ε hε h4
  obtain ⟨m₆, hft'⟩ := hft ε hε h5
  obtain ⟨m₇, c, hc, C', hib'⟩ := hib ε hε h6
  obtain ⟨m₈, hrs'⟩ := hrs ε hε h7
  obtain ⟨m₉, hm₉⟩ := tiles_sum_small κ (max C' 0) c ε p hc hε
  obtain ⟨m₁₀, hm₁₀⟩ := exists_rpow_ge (by linarith : 0 < σ + ε) (9 / ζs)
  refine ⟨max (max (max m₁ m₂) (max m₃ m₄)) (max (max m₅ m₆) (max (max m₇ m₈) (max m₉ (max m₁₀ 1)))),
    max c₂ 0 + 1, fun m hm G y β hcore T hT => ?_⟩
  have hm1 : m₁ ≤ m := by omega
  have hm2 : m₂ ≤ m := by omega
  have hm3 : m₃ ≤ m := by omega
  have hm4 : m₄ ≤ m := by omega
  have hm5 : m₅ ≤ m := by omega
  have hm6 : m₆ ≤ m := by omega
  have hm7 : m₇ ≤ m := by omega
  have hm8 : m₈ ≤ m := by omega
  have hm9 : m₉ ≤ m := by omega
  have hm10 : m₁₀ ≤ m := by omega
  have hmpos : 0 < m := by omega
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have : Nonempty (Fin m) := ⟨⟨0, hmpos⟩⟩
  have hMP := hM m hm1 G y β hcore T hT
  have hdet := det_ne_of_goodT hT
  have hΛ : 0 < bigLambda G y := lt_of_lt_of_le (mul_pos hB (Real.rpow_pos_of_pos hmr _)) hcore.lam
  obtain ⟨hρpos, hρle⟩ := hrs' m hm8 G y β hcore
  have hρs' : rho G y ε ≤ ρs := hρle.trans (min_le_left _ _)
  have hρK : rho G y ε ≤ 1 / (|K| + 1) := hρle.trans (min_le_right _ _)
  have hB0 : ∀ θ ∈ B0 T (rho G y ε), ∀ j, |θ j| < Real.pi / 2 := fun θ hθ j => by
    have hb := B0_abs_le hT hρpos.le hθ j
    have : K * rho G y ε < 1 := by
      calc K * rho G y ε ≤ |K| * rho G y ε := mul_le_mul_of_nonneg_right (le_abs_self K) hρpos.le
        _ ≤ |K| * (1 / (|K| + 1)) := mul_le_mul_of_nonneg_left hρK (abs_nonneg K)
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    linarith [Real.pi_gt_three]
  -- `ζ = 9 m^{−σ−ε}`
  have hζpos : 0 < 9 * (m : ℝ) ^ (-σ - ε) := by positivity
  have hζle : 9 * (m : ℝ) ^ (-σ - ε) ≤ ζs := by
    have h := hm₁₀ m hm10
    rw [show -σ - ε = -(σ + ε) by ring, Real.rpow_neg hmr.le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hmr _)]
    rw [div_le_iff₀ hζs] at h
    linarith
  -- the data of `MishaMagic`
  set M := Mlat T with hMdef
  set H : (Fin m → ℝ) → ℂ := fun φ => Fstar G y β (T *ᵥ φ) with hHdef
  set Babs := cellB M \ Bphi m (rho G y ε / (18 * κ ^ 2)) ((m : ℝ) ^ (-σ + ε) / bigLambda G y) with hBabs
  set L : ℕ → ℝ := fun j => max C' 0 * Real.exp (-(c * j * (m : ℝ) ^ ε)) *
    (|T.det|⁻¹ * ‖J0 G y β T (rho G y ε)‖) with hL
  have hX : 0 ≤ |T.det|⁻¹ * ‖J0 G y β T (rho G y ε)‖ := mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (norm_nonneg _)
  have hHmeas : Measurable H :=
    (measurable_Fstar G y β).comp (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  have hHbdd : ∃ C, ∀ x, ‖H x‖ ≤ C := ⟨1, fun x => (norm_Fstar_le G y β _).trans (norm_Fbeta_le_one G y β _)⟩
  have hHper : ∀ x (k : Fin m → ℤ), H (x + M *ᵥ fun j => (k j : ℝ)) = H x := by
    intro x k
    have : T *ᵥ (x + M *ᵥ fun j => (k j : ℝ)) = T *ᵥ x + fun j => (k j : ℝ) * (2 * Real.pi) := by
      rw [mulVec_add, mulVec_mulVec, hMdef, Mlat, Matrix.mul_smul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), smul_mulVec, one_mulVec]
      congr 1
      funext j
      simp [mul_comm]
    simp only [hHdef, this, Fstar_add_two_pi]
  have hBabsMeas : MeasurableSet Babs := (measurableSet_cellB M).diff (measurableSet_Bphi _ _)
  have hS : {x | x ∈ cellB M ∧ 9 * (m : ℝ) ^ (-σ - ε) * m * rho G y ε / 3 <
      ∑ j, if rho G y ε / 3 < |x j| then |x j| else 0} ⊆ Babs := fun x ⟨hx, hlt⟩ =>
    ⟨hx, fun hphi => absurd (s_property (σ := σ) hΛ hmpos hκ hphi) (not_le.mpr hlt)⟩
  have hLnn : ∀ j, 0 ≤ L j := fun j =>
    mul_nonneg (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) hX
  have hTile : ∀ J lo hi w, 1 ≤ J.card → Tile M (rho G y ε) Babs J lo hi w →
      ‖sliceInt H J lo hi w‖ ≤ L J.card := by
    intro J lo hi w hJ htile
    have hsum := hts' m hm5 G y β hcore T hT hMP J lo hi w htile
    have hbig : ∀ j ∈ J, rho G y ε / (9 * κ ^ 2) < |w j| := fun j hj => by
      have h := htile.big j hj
      have hsup : (⨆ i, M i i) ≤ κ := ciSup_le fun i => (hMP.diag i).2
      have hsupge : M j j ≤ ⨆ i, M i i := le_ciSup (f := fun i => M i i) (Set.finite_range _).bddAbove j
      have hMjj := (hMP.diag j).1
      have hMjjpos : 0 < M j j := lt_of_lt_of_le (inv_pos.mpr hκpos) hMjj
      have hsuppos : 0 < ⨆ i, M i i := lt_of_lt_of_le hMjjpos hsupge
      calc rho G y ε / (9 * κ ^ 2) = rho G y ε * κ⁻¹ / (9 * κ) := by field_simp
        _ ≤ rho G y ε * M j j / (9 * ⨆ i, M i i) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hMjj hρpos.le) (by positivity) (by linarith)
        _ < |w j| := h
    have hslice : sliceInt H J lo hi w = sliceInt (fun φ => FourierAux.Fbeta G y β (T *ᵥ φ)) J lo hi w := by
      unfold sliceInt
      refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Icc) fun z hz => ?_
      have hw : ∀ j ∈ J, (w + extJ J z) j = w j := fun j hj => by simp [extJ, hj]
      refine hft' m hm6 G y β hcore T hT J (w + extJ J z) (fun j hj => ?_) (fun j hj => ?_) ?_
      · have hz' := hz ⟨j, hj⟩ (Set.mem_univ _)
        have hcb := htile.cuboid j hj
        simp only [Pi.add_apply, extJ, hj, ↓reduceDIte, htile.supp j hj, zero_add]
        rw [abs_le]
        constructor <;> linarith [hz'.1, hz'.2]
      · rw [hw j hj]; exact hbig j hj
      · rw [sum_congr rfl fun j hj => by rw [hw j hj]]; exact hsum
    rw [hslice]
    refine (hib' m hm7 G y β hcore T hT J lo hi w hJ htile.cuboid htile.near htile.supp hbig hsum).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) hX
  have hmain := hMM m M hMP _ _ hζpos hζle hρpos hρs' H hHmeas hHbdd hHper Babs hBabsMeas Set.sdiff_subset hS L
    hLnn hTile
  have heq := near0_eq G y β hdet hmpos hB0
  have hcθ := hGPc'' m hm3 G y β hcore T hT
  rw [show 1 / (18 * κ ^ 2) * rho G y ε = rho G y ε / (18 * κ ^ 2) by ring] at hcθ
  have hbabs := babs_bound G y β hdet hcθ (hpi' m hm4 G y β hcore)
  have hgpb := hGPb'' m hm2 G y β hcore T hT
  have htiles : ∑ j ∈ Icc 1 m, (2 * κ * m) ^ j * L j ≤
      (m : ℝ) ^ (-(p : ℝ)) * (|T.det|⁻¹ * ‖J0 G y β T (rho G y ε)‖) := by
    have h := hm₉ m hm9
    have hs : ∑ j ∈ Icc 1 m, (2 * κ * m) ^ j * L j = (∑ j ∈ Icc 1 m, (2 * κ * m) ^ j *
        (max C' 0 * Real.exp (-(c * j * (m : ℝ) ^ ε)))) * (|T.det|⁻¹ * ‖J0 G y β T (rho G y ε)‖) := by
      rw [sum_mul]; refine sum_congr rfl fun j _ => ?_; simp only [hL]; ring
    rw [hs]
    exact mul_le_mul_of_nonneg_right h hX
  have hdpos : 0 < |T.det| := abs_pos.mpr hdet
  have hmp : 0 ≤ (m : ℝ) ^ (-(p : ℝ)) := Real.rpow_nonneg hmr.le _
  beta_reduce
  rw [heq, norm_smul, Real.norm_eq_abs, abs_abs]
  calc |T.det| * ‖∫ φ in cellB M \ Ucube m (rho G y ε), H φ‖
      ≤ |T.det| * ((∫ x in Babs, ‖H x‖) + ∑ j ∈ Icc 1 m, (2 * κ * m) ^ j * L j) :=
        mul_le_mul_of_nonneg_left hmain hdpos.le
    _ = |T.det| * (∫ x in Babs, ‖H x‖) + |T.det| * ∑ j ∈ Icc 1 m, (2 * κ * m) ^ j * L j := by ring
    _ ≤ c₂ * (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖ +
          |T.det| * ((m : ℝ) ^ (-(p : ℝ)) * (|T.det|⁻¹ * ‖J0 G y β T (rho G y ε)‖)) :=
        add_le_add (hbabs.trans hgpb) (mul_le_mul_of_nonneg_left htiles hdpos.le)
    _ = c₂ * (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖ +
          (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖ := by
        field_simp
    _ ≤ max c₂ 0 * (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖ +
          (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖ := by
        gcongr; exact le_max_left _ _
    _ = (max c₂ 0 + 1) * (m : ℝ) ^ (-(p : ℝ)) * ‖J0 G y β T (rho G y ε)‖ := by ring

end MainAux

end RegularSampling.IM
