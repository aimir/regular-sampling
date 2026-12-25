/-
  Certified numerics: the determinant and adjugate of a bordered matrix (Schur complement).

  For `M = [[A, b], [cᵀ, d]]` with `det A ≠ 0`, `u = adj(A) b`, `w = cᵀ adj(A)`, `s = cᵀ adj(A) b`:
  `det M = d det A − s`, and, if also `det M ≠ 0`,
  `adj M = [[(det M · adj A + u wᵀ)/det A, −u], [−wᵀ, det A]]` (`border_det`, `border_adj`).
  Applied to the leading principal submatrices, this computes the determinant and adjugate of an integer matrix
  with positive leading minors in exact integer arithmetic (every division is exact).
-/
import Mathlib

namespace RegularSampling.Border

open Matrix Finset

variable {K : Type*} [Field K] {k : ℕ}

/-- The blocks of a bordered matrix. -/
def bA (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) : Matrix (Fin k) (Fin k) K := M.submatrix Fin.castSucc Fin.castSucc
def bb (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) : Fin k → K := fun i => M i.castSucc (Fin.last k)
def bc (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) : Fin k → K := fun j => M (Fin.last k) j.castSucc
def bd (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) : K := M (Fin.last k) (Fin.last k)

def bu (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) : Fin k → K := (bA M).adjugate *ᵥ bb M
def bw (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) : Fin k → K := bc M ᵥ* (bA M).adjugate
def bs (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) : K := bc M ⬝ᵥ bu M
def bΔ (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) : K := bd M * (bA M).det - bs M

/-- The candidate adjugate, scaled by `det A`. -/
def bX (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) : Matrix (Fin (k + 1)) (Fin (k + 1)) K := fun p q =>
  Fin.lastCases (Fin.lastCases ((bA M).det * (bA M).det) (fun j => -((bA M).det * bw M j)) q)
    (fun i => Fin.lastCases (-((bA M).det * bu M i)) (fun j => bΔ M * (bA M).adjugate i j + bu M i * bw M j) q) p

theorem A_bu (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (i : Fin k) :
    ∑ l, M i.castSucc l.castSucc * bu M l = (bA M).det * bb M i := by
  have h := congrArg (fun X => (X *ᵥ bb M) i) (mul_adjugate (bA M))
  simp only [← mulVec_mulVec] at h
  rw [smul_mulVec, one_mulVec] at h
  simpa [mulVec, dotProduct, bA, bu] using h

theorem A_adj (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (i j : Fin k) :
    ∑ l, M i.castSucc l.castSucc * (bA M).adjugate l j = if i = j then (bA M).det else 0 := by
  have h := congrFun (congrFun (mul_adjugate (bA M)) i) j
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at h
  simpa [bA] using h

/-- **The bordered product**: `M · X = (det A · Δ) I`. -/
theorem mul_bX (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) : M * bX M = ((bA M).det * bΔ M) • 1 := by
  ext p q
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  induction p using Fin.lastCases with
  | last =>
    induction q using Fin.lastCases with
    | last =>
      simp only [bX, Fin.lastCases_last, Fin.lastCases_castSucc, eq_self_iff_true, ↓reduceIte, mul_one]
      have : ∑ x : Fin k, M (Fin.last k) x.castSucc * -((bA M).det * bu M x) = -((bA M).det * bs M) := by
        simp only [bs, dotProduct, bc, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun x _ => by ring
      rw [this]; unfold bΔ bd; ring
    | cast j =>
      simp only [bX, Fin.lastCases_last, Fin.lastCases_castSucc,
        if_neg (Fin.castSucc_ne_last j).symm, mul_zero]
      have h1 : ∑ x : Fin k, M (Fin.last k) x.castSucc * (bΔ M * (bA M).adjugate x j + bu M x * bw M j) =
          bΔ M * bw M j + bs M * bw M j := by
        simp only [mul_add, Finset.sum_add_distrib]
        congr 1
        · simp only [bw, vecMul, dotProduct, bc, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by ring
        · simp only [bs, dotProduct, bc, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
      rw [h1]; unfold bΔ bd; ring
  | cast i =>
    induction q using Fin.lastCases with
    | last =>
      simp only [bX, Fin.lastCases_last, Fin.lastCases_castSucc, if_neg (Fin.castSucc_ne_last i), mul_zero]
      have h1 : ∑ x : Fin k, M i.castSucc x.castSucc * -((bA M).det * bu M x) = -((bA M).det * ((bA M).det * bb M i)) := by
        rw [← A_bu M i, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [h1]; unfold bb; ring
    | cast j =>
      simp only [bX, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.castSucc_inj]
      have h1 : ∑ x : Fin k, M i.castSucc x.castSucc * (bΔ M * (bA M).adjugate x j + bu M x * bw M j) =
          bΔ M * (if i = j then (bA M).det else 0) + (bA M).det * bb M i * bw M j := by
        simp only [mul_add, Finset.sum_add_distrib]
        rw [← A_adj M i j, ← A_bu M i, Finset.mul_sum, Finset.sum_mul]
        congr 1 <;> exact Finset.sum_congr rfl fun x _ => by ring
      rw [h1]
      split_ifs <;> (unfold bb; ring)

theorem adj_last (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) : M.adjugate (Fin.last k) (Fin.last k) = (bA M).det := by
  rw [adjugate_fin_succ_eq_det_submatrix]
  simp [Fin.succAbove_last, bA]

theorem adj_mul_bX (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) :
    M.det • bX M = ((bA M).det * bΔ M) • M.adjugate := by
  have h1 : M.adjugate * (M * bX M) = M.det • bX M := by
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have h2 : M.adjugate * (M * bX M) = ((bA M).det * bΔ M) • M.adjugate := by
    rw [mul_bX, Matrix.mul_smul, Matrix.mul_one]
  exact h1.symm.trans h2

/-- **The determinant of a bordered matrix.** -/
theorem border_det (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (hA : (bA M).det ≠ 0) : M.det = bΔ M := by
  have h3 := congrFun (congrFun (adj_mul_bX M) (Fin.last k)) (Fin.last k)
  simp only [Matrix.smul_apply, smul_eq_mul, bX, Fin.lastCases_last, adj_last] at h3
  have : (bA M).det * (bA M).det ≠ 0 := mul_ne_zero hA hA
  apply mul_right_cancel₀ this
  rw [h3]; ring

/-- **The adjugate of a bordered matrix**, scaled by `det A`. -/
theorem border_adj (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) (hA : (bA M).det ≠ 0) (hM : M.det ≠ 0) :
    (bA M).det • M.adjugate = bX M := by
  have h := adj_mul_bX M
  rw [← border_det M hA] at h
  have h2 : M.det • bX M = M.det • ((bA M).det • M.adjugate) := by
    rw [h, smul_smul, mul_comm]
  exact (smul_right_injective _ hM h2).symm


/-! ### The algorithm on integer matrices -/

/-- The leading `k × k` block. -/
def lead (N : ℕ → ℕ → ℤ) (k : ℕ) : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => N i j

/-- One bordering step: from the determinant and adjugate of the leading `k × k` block to those of the next. -/
def bstep (N : ℕ → ℕ → ℤ) (k : ℕ) (D : ℤ) (Ad : ℕ → ℕ → ℤ) : ℤ × (ℕ → ℕ → ℤ) :=
  let u : ℕ → ℤ := fun i => ∑ j ∈ range k, Ad i j * N j k
  let w : ℕ → ℤ := fun j => ∑ i ∈ range k, N k i * Ad i j
  let D' := N k k * D - ∑ i ∈ range k, N k i * u i
  (D', fun i j => if i < k ∧ j < k then (D' * Ad i j + u i * w j) / D
    else if i < k ∧ j = k then -u i else if i = k ∧ j < k then -w j else if i = k ∧ j = k then D else 0)

/-- **Determinant and adjugate by bordering.** -/
def bord (N : ℕ → ℕ → ℤ) : ℕ → ℤ × (ℕ → ℕ → ℤ)
  | 0 => (1, fun _ _ => 0)
  | k + 1 => bstep N k (bord N k).1 (bord N k).2

theorem lead_castSucc (N : ℕ → ℕ → ℤ) (k : ℕ) :
    bA ((Int.castRingHom ℚ).mapMatrix (lead N (k + 1))) = (Int.castRingHom ℚ).mapMatrix (lead N k) := by
  ext i j; rfl

theorem bord_spec (N : ℕ → ℕ → ℤ) : ∀ k, (∀ k' ≤ k, (lead N k').det ≠ 0) →
    (bord N k).1 = (lead N k).det ∧
      ∀ i j (hi : i < k) (hj : j < k), (bord N k).2 i j = (lead N k).adjugate ⟨i, hi⟩ ⟨j, hj⟩
  | 0, _ => ⟨by simp [bord, lead], fun i j hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1, h => by
    obtain ⟨hD, hAd⟩ := bord_spec N k fun k' hk' => h k' (by omega)
    set Mq := (Int.castRingHom ℚ).mapMatrix (lead N (k + 1)) with hMq
    have hA : bA Mq = (Int.castRingHom ℚ).mapMatrix (lead N k) := lead_castSucc N k
    have hdetA : (bA Mq).det = ((lead N k).det : ℚ) := by rw [hA, ← RingHom.map_det, eq_intCast]
    have hadjA : ∀ i j : Fin k, (bA Mq).adjugate i j = ((lead N k).adjugate i j : ℚ) := by
      intro i j; rw [hA, ← RingHom.map_adjugate]; rfl
    have hA0 : (bA Mq).det ≠ 0 := by rw [hdetA]; exact_mod_cast h k (by omega)
    have hM0 : Mq.det ≠ 0 := by
      rw [hMq, ← RingHom.map_det, eq_intCast]; exact_mod_cast h (k + 1) le_rfl
    set D := (bord N k).1 with hDd
    set Ad := (bord N k).2 with hAdd
    have hD0 : D ≠ 0 := by rw [hD]; exact h k (by omega)
    set u : ℕ → ℤ := fun i => ∑ j ∈ range k, Ad i j * N j k with hu
    set w : ℕ → ℤ := fun j => ∑ i ∈ range k, N k i * Ad i j with hw
    have hbb : ∀ j : Fin k, bb Mq j = (N j k : ℚ) := fun j => rfl
    have hbc : ∀ j : Fin k, bc Mq j = (N k j : ℚ) := fun j => rfl
    have hbd : bd Mq = (N k k : ℚ) := rfl
    have hbu : ∀ i : Fin k, bu Mq i = (u i : ℚ) := by
      intro i
      simp only [bu, mulVec, dotProduct, hadjA, hbb, hu]
      push_cast
      rw [← Fin.sum_univ_eq_sum_range (fun j => (Ad i j : ℚ) * (N j k : ℚ))]
      exact Finset.sum_congr rfl fun j _ => by rw [hAd i j i.2 j.2]
    have hbw : ∀ j : Fin k, bw Mq j = (w j : ℚ) := by
      intro j
      simp only [bw, vecMul, dotProduct, hadjA, hbc, hw]
      push_cast
      rw [← Fin.sum_univ_eq_sum_range (fun i => (N k i : ℚ) * (Ad i j : ℚ))]
      exact Finset.sum_congr rfl fun i _ => by rw [hAd i j i.2 j.2]
    have hbs : bs Mq = ((∑ i ∈ range k, N k i * u i : ℤ) : ℚ) := by
      simp only [bs, dotProduct, hbu, hbc]
      push_cast
      exact Fin.sum_univ_eq_sum_range (fun i => (N k i : ℚ) * (u i : ℚ)) k
    have hΔ : bΔ Mq = ((N k k * D - ∑ i ∈ range k, N k i * u i : ℤ) : ℚ) := by
      rw [bΔ, hbd, hdetA, hbs, ← hD]; push_cast; ring
    have hdet : (lead N (k + 1)).det = N k k * D - ∑ i ∈ range k, N k i * u i := by
      have h1 := border_det Mq hA0
      rw [hMq, ← RingHom.map_det, eq_intCast, ← hMq, hΔ] at h1
      exact_mod_cast h1
    have hX := border_adj Mq hA0 hM0
    have hentry : ∀ (p q : Fin (k + 1)), (D : ℚ) * ((lead N (k + 1)).adjugate p q : ℚ) = bX Mq p q := by
      intro p q
      rw [← hX, Matrix.smul_apply, smul_eq_mul, hdetA, ← hD, hMq, ← RingHom.map_adjugate]; rfl
    show (bstep N k D Ad).1 = _ ∧ ∀ i j (hi : i < k + 1) (hj : j < k + 1), (bstep N k D Ad).2 i j = _
    refine ⟨hdet.symm, fun i j hi hj => ?_⟩
    simp only [bstep]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi' <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | hj'
    · rw [if_pos ⟨hi', hj'⟩]
      have e := hentry (Fin.castSucc ⟨i, hi'⟩) (Fin.castSucc ⟨j, hj'⟩)
      simp only [bX, Fin.lastCases_castSucc, hΔ, hbu, hbw, hadjA] at e
      have e2 : D * (lead N (k + 1)).adjugate ⟨i, hi⟩ ⟨j, hj⟩ =
          (N k k * D - ∑ i ∈ range k, N k i * u i) * Ad i j + u i * w j := by
        rw [hAd i j hi' hj']; exact_mod_cast e
      rw [← e2, Int.mul_ediv_cancel_left _ hD0]
    · rw [if_neg (by omega), if_pos ⟨hi', hj'⟩]
      have hq : (⟨j, hj⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hj'
      have hp : (⟨i, hi⟩ : Fin (k + 1)) = Fin.castSucc ⟨i, hi'⟩ := rfl
      rw [hp, hq]
      have e := hentry (Fin.castSucc ⟨i, hi'⟩) (Fin.last k)
      simp only [bX, Fin.lastCases_castSucc, Fin.lastCases_last, hbu, hdetA, ← hD] at e
      have e2 : D * (lead N (k + 1)).adjugate (Fin.castSucc ⟨i, hi'⟩) (Fin.last k) = D * -u i := by
        have : ((D * (lead N (k + 1)).adjugate (Fin.castSucc ⟨i, hi'⟩) (Fin.last k) : ℤ) : ℚ) =
            ((D * -u i : ℤ) : ℚ) := by
          push_cast; rw [e]; ring
        exact_mod_cast this
      exact (mul_left_cancel₀ hD0 e2).symm
    · rw [if_neg (by omega), if_neg (by omega), if_pos ⟨hi', hj'⟩]
      have hp : (⟨i, hi⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hi'
      have hq : (⟨j, hj⟩ : Fin (k + 1)) = Fin.castSucc ⟨j, hj'⟩ := rfl
      rw [hp, hq]
      have e := hentry (Fin.last k) (Fin.castSucc ⟨j, hj'⟩)
      simp only [bX, Fin.lastCases_castSucc, Fin.lastCases_last, hbw, hdetA, ← hD] at e
      have e2 : D * (lead N (k + 1)).adjugate (Fin.last k) (Fin.castSucc ⟨j, hj'⟩) = D * -w j := by
        have : ((D * (lead N (k + 1)).adjugate (Fin.last k) (Fin.castSucc ⟨j, hj'⟩) : ℤ) : ℚ) =
            ((D * -w j : ℤ) : ℚ) := by
          push_cast; rw [e]; ring
        exact_mod_cast this
      exact (mul_left_cancel₀ hD0 e2).symm
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨hi', hj'⟩]
      have hp : (⟨i, hi⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hi'
      have hq : (⟨j, hj⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hj'
      rw [hp, hq]
      have e := hentry (Fin.last k) (Fin.last k)
      simp only [bX, Fin.lastCases_last, hdetA, ← hD] at e
      have e2 : D * (lead N (k + 1)).adjugate (Fin.last k) (Fin.last k) = D * D := by
        have : ((D * (lead N (k + 1)).adjugate (Fin.last k) (Fin.last k) : ℤ) : ℚ) = ((D * D : ℤ) : ℚ) := by
          push_cast; exact e
        exact_mod_cast this
      exact (mul_left_cancel₀ hD0 e2).symm

end RegularSampling.Border
