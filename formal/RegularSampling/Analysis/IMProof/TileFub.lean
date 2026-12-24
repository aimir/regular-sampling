/-
  [IM] §4.3 (Isaev–McKay, arXiv:2508.18731, https://arxiv.org/abs/2508.18731): Gaussian dummy variables on `J`.
  An integral over the cuboid `Π_{j∉J}[lo_j, hi_j]` of `h(y)e^{−τ|y|²/2}`, with `h` depending only on the coordinates
  outside `J`, equals `Z_{J^c}·E h(X̂)`, where `X̂` is the Gaussian truncated to the box with `[−r, r]` on `J`
  (Fubini: the `J`-coordinates of `X̂` are independent of the others and `h` ignores them).
-/
import RegularSampling.Analysis.IMProof.GenBoxBase
import RegularSampling.Analysis.IMProof.TileMat
import RegularSampling.Analysis.IMProof.MishaInt

namespace RegularSampling.IM

namespace IBoundAux

open Finset Matrix MeasureTheory MainAux MishaAux DaughterAux

variable {m : ℕ}

/-- The box with `[lo_j, hi_j]` off `J` and `[−r, r]` on `J`. -/
def boxJ (J : Finset (Fin m)) (lo hi : Fin m → ℝ) (r : ℝ) : Set (Fin m → ℝ) :=
  Set.univ.pi fun j => Set.Icc (if j ∈ J then -r else lo j) (if j ∈ J then r else hi j)

theorem boxJ_eq (J : Finset (Fin m)) (lo hi : Fin m → ℝ) (r : ℝ) :
    boxJ J lo hi r = box (fun j => if j ∈ J then -r else lo j) (fun j => if j ∈ J then r else hi j) := rfl

/-- The cuboid `Π_{j∉J}[lo_j, hi_j]`. -/
def cubJc (J : Finset (Fin m)) (lo hi : Fin m → ℝ) : Set ({j // j ∉ J} → ℝ) :=
  Set.univ.pi fun j => Set.Icc (lo j) (hi j)

/-- The cube `[−r, r]^J`. -/
def cubJ (J : Finset (Fin m)) (r : ℝ) : Set ({i // ¬ i ∉ J} → ℝ) := Set.univ.pi fun _ => Set.Icc (-r) r

theorem joinJ_mem_boxJ (J : Finset (Fin m)) (lo hi : Fin m → ℝ) (r : ℝ) (a : {i // ¬ i ∉ J} → ℝ)
    (b : {j // j ∉ J} → ℝ) : joinJ J a b ∈ boxJ J lo hi r ↔ b ∈ cubJc J lo hi ∧ a ∈ cubJ J r := by
  simp only [boxJ, cubJc, cubJ, Set.mem_univ_pi, Set.mem_Icc]
  constructor
  · intro h
    refine ⟨fun j => ?_, fun i => ?_⟩
    · have := h j.1
      simp only [joinJ, dif_pos j.2, if_neg j.2] at this
      exact this
    · have hi : i.1 ∈ J := not_not.1 i.2
      have := h i.1
      simp only [joinJ, dif_neg i.2, if_pos hi] at this
      exact this
  · rintro ⟨hb, ha⟩ j
    by_cases hj : j ∈ J
    · have := ha ⟨j, not_not.2 hj⟩
      simp only [joinJ, dif_neg (not_not.2 hj), if_pos hj]
      exact this
    · simp only [joinJ, dif_pos hj, if_neg hj]
      exact hb ⟨j, hj⟩

theorem joinJ_restrict (J : Finset (Fin m)) (x : Fin m → ℝ) :
    joinJ J (fun i => x i.1) (fun j => x j.1) = x := by
  funext j; by_cases hj : j ∉ J <;> simp [joinJ, hj]

/-- **Fubini on `boxJ`** for a product integrand. -/
theorem setIntegral_boxJ {𝕜 : Type*} [RCLike 𝕜] (J : Finset (Fin m)) (lo hi : Fin m → ℝ) (r : ℝ)
    (f : ({j // j ∉ J} → ℝ) → 𝕜) (g : ({i // ¬ i ∉ J} → ℝ) → 𝕜) :
    ∫ x in boxJ J lo hi r, f (fun j => x j.1) * g (fun i => x i.1) =
      (∫ b in cubJc J lo hi, f b) * ∫ a in cubJ J r, g a := by
  obtain ⟨e, he⟩ : ∃ e, e = MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => ℝ) (· ∉ J) := ⟨_, rfl⟩
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => (volume : Measure ℝ)) (· ∉ J)
  rw [← volume_pi, ← volume_pi, ← volume_pi, ← he] at hmp
  have hpre : e ⁻¹' (cubJc J lo hi ×ˢ cubJ J r) = boxJ J lo hi r := by
    ext x
    subst he
    rw [Set.mem_preimage, Set.mem_prod]
    show (fun j : {j // j ∉ J} => x j.1) ∈ cubJc J lo hi ∧ (fun i : {i // ¬ i ∉ J} => x i.1) ∈ cubJ J r ↔ _
    rw [← joinJ_mem_boxJ, joinJ_restrict]
  have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun z => f z.1 * g z.2)
    (cubJc J lo hi ×ˢ cubJ J r)
  rw [hpre] at h1
  have h2 : ∫ x in boxJ J lo hi r, f (fun j => x j.1) * g (fun i => x i.1) =
      ∫ x in boxJ J lo hi r, (fun z : ({j // j ∉ J} → ℝ) × ({i // ¬ i ∉ J} → ℝ) => f z.1 * g z.2) (e x) := by
    subst he; rfl
  rw [h2, h1, ← Measure.prod_restrict, integral_prod_mul]

theorem Pm_mulVec_eq_extJ (J : Finset (Fin m)) (x : Fin m → ℝ) :
    Pm J *ᵥ x = extJ J (fun j => x j.1) := by
  rw [Pm_mulVec]; funext j; by_cases hj : j ∈ J <;> simp [extJ, hj]

theorem gwt_split (J : Finset (Fin m)) (τ : ℝ) (x : Fin m → ℝ) :
    gwt τ x = gwt τ (extJ J (fun j => x j.1)) * gwt τ (wJ J (fun i => x i.1)) := by
  unfold gwt
  rw [← Real.exp_add]
  congr 1
  have : ∀ j, x j ^ 2 = (extJ J (fun j => x j.1)) j ^ 2 + (wJ J (fun i => x i.1)) j ^ 2 := fun j => by
    by_cases hj : j ∈ J <;> simp [extJ, wJ, hj]
  rw [sum_congr rfl fun j _ => this j, sum_add_distrib]
  ring

/-- **Dummy variables on `J`**: `∫_{cuboid} h(y)e^{−τ|y|²/2} dy = Z_{J^c}·E h(X̂)`, `X̂` truncated to `boxJ`. -/
theorem slice_eset (J : Finset (Fin m)) (lo hi : Fin m → ℝ) {r τ : ℝ} (hr : 0 < r)
    (hlh : ∀ j, j ∉ J → lo j < hi j) (h : (Fin m → ℝ) → ℂ) (hP : ∀ x, h x = h (Pm J *ᵥ x)) :
    ∫ y in cubJc J lo hi, h (extJ J y) * (gwt τ (extJ J y) : ℂ) =
      ((∫ y in cubJc J lo hi, gwt τ (extJ J y) : ℝ) : ℂ) * Eset τ (boxJ J lo hi r) h := by
  set I₁ := ∫ y in cubJc J lo hi, h (extJ J y) * (gwt τ (extJ J y) : ℂ) with hI₁
  set Z₁ := ∫ y in cubJc J lo hi, gwt τ (extJ J y) with hZ₁
  set Z₂ := ∫ a in cubJ J r, gwt τ (wJ J a) with hZ₂
  have hnum : ∫ x in boxJ J lo hi r, h x * (gwt τ x : ℂ) = I₁ * (Z₂ : ℂ) := by
    have e1 : ∀ x : Fin m → ℝ, h x * (gwt τ x : ℂ) =
        (h (extJ J (fun j => x j.1)) * (gwt τ (extJ J (fun j => x j.1)) : ℂ)) *
          ((gwt τ (wJ J (fun i => x i.1)) : ℝ) : ℂ) := fun x => by
      rw [hP x, Pm_mulVec_eq_extJ, gwt_split J τ x]; push_cast; ring
    rw [show (fun x => h x * (gwt τ x : ℂ)) = fun x => (h (extJ J (fun j => x j.1)) *
        (gwt τ (extJ J (fun j => x j.1)) : ℂ)) * ((gwt τ (wJ J (fun i => x i.1)) : ℝ) : ℂ) from funext e1]
    rw [setIntegral_boxJ J lo hi r (fun b => h (extJ J b) * (gwt τ (extJ J b) : ℂ))
      (fun a => ((gwt τ (wJ J a) : ℝ) : ℂ)), integral_complex_ofReal]
  have hden : ∫ x in boxJ J lo hi r, gwt τ x = Z₁ * Z₂ := by
    have e1 : ∀ x : Fin m → ℝ, gwt τ x = gwt τ (extJ J (fun j => x j.1)) * gwt τ (wJ J (fun i => x i.1)) :=
      fun x => gwt_split J τ x
    rw [show (fun x => gwt τ x) = fun x => gwt τ (extJ J (fun j => x j.1)) * gwt τ (wJ J (fun i => x i.1)) from
      funext e1]
    exact setIntegral_boxJ J lo hi r (fun b => gwt τ (extJ J b)) (fun a => gwt τ (wJ J a))
  have hpos : 0 < Z₁ * Z₂ := by
    rw [← hden]
    rw [boxJ_eq]
    refine box_gwt_pos τ fun j => ?_
    by_cases hj : j ∈ J
    · simp only [hj, ↓reduceIte]; linarith
    · simp only [hj, ↓reduceIte]; exact hlh j hj
  have hZ₂ : (Z₂ : ℂ) ≠ 0 := by
    have : Z₂ ≠ 0 := fun h0 => by rw [h0, mul_zero] at hpos; exact lt_irrefl _ hpos
    exact_mod_cast this
  have hZ₁ : (Z₁ : ℂ) ≠ 0 := by
    have : Z₁ ≠ 0 := fun h0 => by rw [h0, zero_mul] at hpos; exact lt_irrefl _ hpos
    exact_mod_cast this
  unfold Eset
  rw [hnum, hden]
  push_cast
  field_simp

end IBoundAux

end RegularSampling.IM
