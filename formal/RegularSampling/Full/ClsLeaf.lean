/-
  M5, classification: the program on the node body's registers.

  `clsCore` runs on 29 working registers; `gEmb` places them in the node body's register file (the inputs `n, d, E, A`
  on the top registers, the code on scratch register 0, the rest on scratch registers `1 … 24`). The renamed program
  writes the type code and leaves everything else as it was (`exec_cls`).
-/
import RegularSampling.Full.ClsProg
import RegularSampling.Full.RSNode

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

/-- A merge is determined by its values on and off the image. -/
theorem merge_eq_of {a b : ℕ} {f : Fin a → Fin b} (hf : Function.Injective f) (τ τ' : Fin b → ℕ) (σ : Fin a → ℕ)
    (h1 : ∀ i, τ' (f i) = σ i) (h2 : ∀ j, (∀ i, f i ≠ j) → τ' j = τ j) : merge f τ σ = τ' := by
  funext j
  by_cases h : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := h; rw [merge_apply hf, h1]
  · rw [merge_apply_of _ _ (fun i hi => h ⟨i, hi⟩), h2 j (fun i hi => h ⟨i, hi⟩)]

variable (w : ℕ) (hw : 24 ≤ w)

/-- The placement of the working registers. -/
def gEmb : Fin (12 + 17) → Fin (14 + (w + 1)) := fun j =>
  Fin.addCases (fun i : Fin 12 => if h : i.val < 4 then Fin.castAdd (w + 1) ⟨i.val, by omega⟩
      else Fin.natAdd 14 ⟨13 + i.val, by omega⟩)
    (fun i : Fin 17 => Fin.natAdd 14 ⟨i.val, by omega⟩) j

theorem gEmb_rR (i : Fin 12) : gEmb w hw (rR i) = if h : i.val < 4 then Fin.castAdd (w + 1) ⟨i.val, by omega⟩
    else Fin.natAdd 14 ⟨13 + i.val, by omega⟩ := by
  simp [gEmb, rR]

theorem gEmb_cR (i : Fin 17) : gEmb w hw (cR i) = Fin.natAdd 14 ⟨i.val, by omega⟩ := by
  simp [gEmb, cR]

theorem gEmb_val (j : Fin (12 + 17)) : (gEmb w hw j).val =
    if j.val < 4 then j.val else if j.val < 12 then 27 + j.val else j.val + 2 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [gEmb, Fin.addCases_left]
    split_ifs with h1 h2 <;> simp_all <;> omega
  · simp only [gEmb, Fin.addCases_right, Fin.natAdd_mk, Fin.coe_natAdd]
    split_ifs <;> simp_all <;> omega

theorem gEmb_injective : Function.Injective (gEmb w hw) := by
  intro x y hxy
  have h := congrArg Fin.val hxy
  rw [gEmb_val, gEmb_val] at h
  have := x.2; have := y.2
  apply Fin.ext
  split_ifs at h <;> omega

theorem nodeSt_natAdd {n : ℕ} (d c : ℕ) (v : RegNode n) (k : Fin (w + 1)) :
    nodeSt (w + 1) n d c v (Fin.natAdd 14 k) = 0 := by simp [nodeSt, topSt]

theorem nodeSt_castAdd {n : ℕ} (d c : ℕ) (v : RegNode n) (k : Fin 14) :
    nodeSt (w + 1) n d c v (Fin.castAdd (w + 1) k) = topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0 k := by
  simp [nodeSt, topSt]

theorem clsSt_natAdd (Θ : FullParams) {n : ℕ} (d c : ℕ) (v : RegNode n) (k : Fin (w + 1)) :
    clsSt w Θ n d c v (Fin.natAdd 14 k) = if k = 0 then tyCode (Θ.nodeType d v) else 0 := by
  unfold clsSt
  split_ifs with hk
  · subst hk; rfl
  · rw [Function.update_of_ne (by intro h; apply hk; exact (Fin.natAdd_inj 14).1 h), nodeSt_natAdd]

theorem clsSt_castAdd (Θ : FullParams) {n : ℕ} (d c : ℕ) (v : RegNode n) (k : Fin 14) :
    clsSt w Θ n d c v (Fin.castAdd (w + 1) k) = topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0 k := by
  unfold clsSt
  rw [Function.update_of_ne (by
    intro h; have h' := congrArg Fin.val h
    simp only [Fin.coe_castAdd, tyR, Fin.coe_natAdd, Fin.val_zero] at h'; omega), nodeSt_castAdd]

theorem nodeSt_comp_gEmb {n : ℕ} (d c : ℕ) (v : RegNode n) :
    nodeSt (w + 1) n d c v ∘ gEmb w hw =
      wS (rdS n d (encE v.E) (encA v.A) 0 0 0 0 0 0 0 0) (clsR 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · show nodeSt (w + 1) n d c v (gEmb w hw (rR i)) = wS _ _ (rR i)
    rw [gEmb_rR, wS_rR]
    fin_cases i <;> first
      | (rw [dif_pos (by decide), nodeSt_castAdd]; rfl)
      | (rw [dif_neg (by decide), nodeSt_natAdd]; rfl)
  · show nodeSt (w + 1) n d c v (gEmb w hw (cR i)) = wS _ _ (cR i)
    rw [gEmb_cR, wS_cR, nodeSt_natAdd]
    fin_cases i <;> rfl

/-- **The classification on the node body's registers.** -/
theorem exec_cls (Θ : FullParams) (hε : 0 < Θ.ε) (hK : 0 < Θ.K) (hδ : 0 < Θ.δZ) (hη : 0 < Θ.ηZ)
    (hC : 0 < Θ.Cstar) (hB : 0 < Θ.B) {n : ℕ} (d c : ℕ) (hd : d ≤ n - 1) (v : RegNode n) :
    ((clsCore Θ).rename (gEmb w hw)).exec (nodeSt (w + 1) n d c v) = clsSt w Θ n d c v := by
  rw [LS.exec_rename (gEmb_injective w hw), nodeSt_comp_gEmb, exec_clsCore_node Θ d v hε hK hδ hη hC hB hd]
  refine merge_eq_of (gEmb_injective w hw) _ _ _ (fun i => ?_) (fun j hj => ?_)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · show clsSt w Θ n d c v (gEmb w hw (rR i)) = wS _ _ (rR i)
      rw [gEmb_rR, wS_rR]
      fin_cases i <;> first
        | (rw [dif_pos (by decide), clsSt_castAdd]; rfl)
        | (rw [dif_neg (by decide), clsSt_natAdd, if_neg (by simp [Fin.ext_iff])]; rfl)
    · show clsSt w Θ n d c v (gEmb w hw (cR i)) = wS _ _ (cR i)
      rw [gEmb_cR, wS_cR, clsSt_natAdd]
      fin_cases i <;> simp [Fin.ext_iff]
  · have hne : j ≠ tyR w := by
      rintro rfl
      exact hj (cR 0) (by rw [gEmb_cR]; rfl)
    simp only [clsSt, Function.update_of_ne hne]

end

end FullParams

end RegularSampling
