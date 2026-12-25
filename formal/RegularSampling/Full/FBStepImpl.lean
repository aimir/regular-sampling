/-
  M5, switching samplers: the machine states of FB's switching step for a degree sequence `D` — a pairing `stE D π`
  and the step's exits `stOut D o` — and the bounds the step's runs need.
-/
import RegularSampling.Full.FBStepRS
import RegularSampling.Graph.FBSucc

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

variable {n : ℕ} (D : DegSeq n)

/-- The owner array. -/
def OWD : ℕ := arr (n + 1) D.ownN D.M

theorem OWD_le : OWD D ≤ VT D.M n :=
  (arr_le (fun t ht => ownN_lt D ht) (by omega)).le.trans (pow_le_VT (by omega) (by omega))

theorem y_le_M {j : Fin n} (hj : j ∈ D.R) : D.y j ≤ D.M := by
  rw [D.M_eq_sum]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj

theorem M2_le : D.M2 ≤ D.M * D.M := by
  unfold DegSeq.M2
  calc ∑ j ∈ D.R, D.y j * (D.y j - 1) ≤ ∑ j ∈ D.R, D.y j * D.M :=
        Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (y_le_M D hj))
    _ = D.M * D.M := by rw [← Finset.sum_mul, ← D.M_eq_sum]

theorem maxDeg_le : D.maxDeg ≤ D.M := Finset.sup_le fun j hj => y_le_M D hj

theorem sumSq_le : D.sumSq ≤ D.M2 * D.M2 := by
  unfold DegSeq.sumSq
  calc ∑ j ∈ D.R, (D.y j * (D.y j - 1)) ^ 2 ≤ ∑ j ∈ D.R, D.y j * (D.y j - 1) * D.M2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [sq]
        exact Nat.mul_le_mul_left _ (Finset.single_le_sum (f := fun j => D.y j * (D.y j - 1))
          (fun _ _ => Nat.zero_le _) hj)
    _ = D.M2 * D.M2 := by rw [← Finset.sum_mul]; rfl

/-- The step's bounds on the stored parameters. -/
theorem stepBounds : D.M2 ≤ VU D.M n ∧ D.M2 * D.M2 ≤ VU D.M n ∧ D.maxDeg ≤ VU D.M n ∧ D.sumSq ≤ VU D.M n := by
  have h1 := M2_le D
  have h2 := maxDeg_le D
  have h3 := sumSq_le D
  have hM4 : D.M * D.M * (D.M * D.M) ≤ VU D.M n := by
    have : D.M * D.M * (D.M * D.M) ≤ (D.M + n + 8) ^ 4 := by
      calc D.M * D.M * (D.M * D.M) = D.M ^ 4 := by ring
        _ ≤ _ := Nat.pow_le_pow_left (by omega) 4
    exact this.trans (poly_le_VU _ _ (by norm_num))
  have hsq : D.M2 * D.M2 ≤ D.M * D.M * (D.M * D.M) := Nat.mul_le_mul h1 h1
  have hMM : D.M * D.M ≤ D.M * D.M * (D.M * D.M) := by
    rcases Nat.eq_zero_or_pos D.M with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ (Nat.mul_pos h h)
  refine ⟨by omega, by omega, ?_, by omega⟩
  have := le_VU (m := D.M) (nv := n) (x := D.M) (by omega)
  omega

theorem pext_lt' (π : D.Pairing) : ∀ s < D.M, D.pext π s < D.M := fun s hs => pext_lt_M D π hs

/-- Merging into the coin area is nine writes. -/
theorem merge_kmap (τ : Fin NU → ℕ) (v0 v1 v2 v3 v4 v5 v6 v7 v8 : ℕ) :
    merge kmap τ ![v0, v1, v2, v3, v4, v5, v6, v7, v8] =
      Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update τ (X 35) v0) (X 36) v1) (X 37) v2) (X 38) v3) (X 39) v4)
        (X 40) v5) (X 41) v6) (X 42) v7) (X 43) v8 := by
  refine merge_eq_of kmap_inj _ _ _ (fun i => ?_) (fun j hj => ?_)
  · fin_cases i <;> simp [kmap, Function.update_apply]
  · have h : ∀ i : Fin 9, j ≠ kmap i := fun i e => hj i e.symm
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4; have h5 := h 5; have h6 := h 6
    have h7 := h 7; have h8 := h 8
    simp only [kmap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7 h8
    simp [Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8]

theorem comp_kmap (τ : Fin NU → ℕ) :
    τ ∘ kmap = ![τ (X 35), τ (X 36), τ (X 37), τ (X 38), τ (X 39), τ (X 40), τ (X 41), τ (X 42), τ (X 43)] := by
  funext i; fin_cases i <;> rfl

/-- The machine state of a pairing between steps. -/
def stE (π : D.Pairing) : Fin NU → ℕ :=
  uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (D.M ^ 4) 0 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0)

/-- The machine states of the step's exits: the pairing (final), or failure. -/
def stOut : Option D.Pairing → Fin NU → ℕ
  | some π => uS (tS (D.M) (D.M + 1) (arr (D.M + 1) (D.pext π) D.M) (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (D.M ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0)
  | none => uS (tS (D.M) (D.M + 1) 0 (OWD D) (n + 1) n 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (xS 0 (D.M ^ 4) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 (D.M2) (D.maxDeg) (D.sumSq) 0 0 0 0 0 0 0 0 0)

end

end FullParams

end RegularSampling
