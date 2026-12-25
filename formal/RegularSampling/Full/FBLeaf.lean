/-
  M5, switching samplers: the FB-fallback leaf.

  The FB part runs on a fixed register file of `NB = 14 + 118` registers; on the node body's `14 + (w + 1)` registers
  (`w ≥ 117`) it is renamed by the inclusion, the extra registers staying zero (`ext`). The node's classified state,
  its node states and its exits are the extensions of the FB part's (`clsSt_eq`, `nodeSt_eq`, `exitSt_eq`).
-/
import RegularSampling.Full.FBCostPoly
import RegularSampling.Full.NodeCost

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### Zero extension -/

section Ext

variable (w : ℕ) (hw : 117 ≤ w)

theorem NB_eq : NB = 132 := rfl

theorem NB_le (hw : 117 ≤ w) : NB ≤ 14 + (w + 1) := by rw [NB_eq]; omega

/-- The inclusion of the FB part's registers. -/
def emb : Fin NB → Fin (14 + (w + 1)) := Fin.castLE (NB_le w hw)

theorem emb_inj : Function.Injective (emb w hw) := Fin.castLE_injective _

/-- Extension by zero registers. -/
def ext (σ : Fin NB → ℕ) : Fin (14 + (w + 1)) → ℕ := fun j => if h : j.val < NB then σ ⟨j.val, h⟩ else 0

theorem ext_emb (σ : Fin NB → ℕ) (i : Fin NB) : ext w σ (emb w hw i) = σ i := by
  unfold ext emb; simp [i.2]

theorem ext_comp (σ : Fin NB → ℕ) : ext w σ ∘ emb w hw = σ := funext (ext_emb w hw σ)

theorem ext_off (σ : Fin NB → ℕ) {j : Fin (14 + (w + 1))} (hj : ∀ i, emb w hw i ≠ j) : ext w σ j = 0 := by
  unfold ext
  rw [dif_neg]
  intro h
  exact hj ⟨j.val, h⟩ (Fin.ext rfl)

theorem merge_emb (σ σ' : Fin NB → ℕ) : merge (emb w hw) (ext w σ) σ' = ext w σ' :=
  merge_eq_of (emb_inj w hw) _ _ _ (fun i => ext_emb w hw σ' i)
    (fun j hj => by rw [ext_off w hw σ' hj, ext_off w hw σ hj])

theorem mszOut_emb (σ : Fin NB → ℕ) : mszOut (emb w hw) (ext w σ) = 0 :=
  Nat.eq_zero_of_le_zero (mszOut_le_of _ fun j hj => by rw [ext_off w hw σ hj, Nat.size_zero])

/-- Extension of the lower registers. -/
def extY (y : Fin 118 → ℕ) : Fin (w + 1) → ℕ := fun j => if h : j.val < 118 then y ⟨j.val, h⟩ else 0

theorem ext_append (t : Fin 14 → ℕ) (y : Fin 118 → ℕ) :
    ext w (Fin.append t y : Fin (14 + 118) → ℕ) = Fin.append t (extY w y) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    unfold ext
    have hNB := NB_eq
    rw [dif_pos (by simp; omega)]
    have : (⟨(Fin.castAdd (w + 1) i).val, by simp; omega⟩ : Fin (14 + 118)) = Fin.castAdd 118 i := Fin.ext rfl
    rw [this, Fin.append_left]
  · rw [Fin.append_right]
    unfold ext extY
    have hNB := NB_eq
    have hNU : NU = 70 := rfl
    by_cases h : i.val < 118
    · rw [dif_pos (by simp; omega), dif_pos h]
      have : (⟨(Fin.natAdd 14 i).val, by simp; omega⟩ : Fin (14 + 118)) = Fin.natAdd 14 ⟨i.val, h⟩ := Fin.ext rfl
      rw [this, Fin.append_right]
    · rw [dif_neg (by simp; omega), dif_neg h]

theorem extY_zero : extY w (0 : Fin 118 → ℕ) = (0 : Fin (w + 1) → ℕ) := by
  funext j; unfold extY; split_ifs <;> rfl

theorem extY_single (c : ℕ) :
    extY w (Function.update (0 : Fin 118 → ℕ) 0 c) = Function.update (0 : Fin (w + 1) → ℕ) 0 c := by
  funext j
  unfold extY
  by_cases h0 : j = 0
  · subst h0; simp
  · rw [Function.update_of_ne h0]
    split_ifs with h
    · rw [Function.update_of_ne]
      · rfl
      · intro e
        apply h0
        have h1 := congrArg Fin.val e
        exact Fin.ext (by rw [Fin.val_zero]; exact h1)
    · rfl

end Ext

/-! ### The zero records -/

theorem eS_zero : eS 0 0 0 0 0 0 0 0 = (0 : Fin 8 → ℕ) := by funext j; fin_cases j <;> rfl
theorem eS_two : eS 2 0 0 0 0 0 0 0 = Function.update (0 : Fin 8 → ℕ) 0 2 := by funext j; fin_cases j <;> rfl
set_option maxRecDepth 20000 in
theorem sS_zero : sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = (0 : Fin 24 → ℕ) := by
  funext j; fin_cases j <;> rfl
set_option maxRecDepth 20000 in
theorem dS_zero : dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = (0 : Fin 16 → ℕ) := by funext j; fin_cases j <;> rfl
set_option maxRecDepth 20000 in
theorem tS_zero : tS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 = (0 : Fin 26 → ℕ) := by
  funext j; fin_cases j <;> rfl
set_option maxRecDepth 20000 in
theorem xS_zero : xS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 =
    (0 : Fin 44 → ℕ) := by
  funext j; fin_cases j <;> rfl

theorem append_zero {m k : ℕ} : (Fin.append (0 : Fin m → ℕ) (0 : Fin k → ℕ)) = (0 : Fin (m + k) → ℕ) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp

theorem uZ_zero : uZ = (0 : Fin NU → ℕ) := by
  unfold uZ uS; rw [tS_zero, xS_zero, append_zero]

theorem nb_zero (t : Fin 14 → ℕ) :
    nb t (eS 0 0 0 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) uZ =
      (Fin.append t (0 : Fin 118 → ℕ) : Fin (14 + 118) → ℕ) := by
  unfold nb
  rw [eS_zero, sS_zero, dS_zero, uZ_zero, append_zero, append_zero, append_zero]

theorem nb_two (t : Fin 14 → ℕ) :
    nb t (eS 2 0 0 0 0 0 0 0) (sS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (dS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) uZ =
      (Fin.append t (Function.update (0 : Fin 118 → ℕ) 0 2) : Fin (14 + 118) → ℕ) := by
  unfold nb
  rw [eS_two, sS_zero, dS_zero, uZ_zero, append_zero, append_zero, ← ap_uL, append_zero]
  rfl

/-! ### The node's states -/

section States

variable (w : ℕ) (hw : 117 ≤ w) {n : ℕ} (d c : ℕ)

theorem nodeSt_eq (v' : RegNode n) : nodeSt (w + 1) n d c v' = ext w (nodeNB d c v') := by
  unfold nodeNB nodeSt topSt
  rw [nb_zero, ext_append, extY_zero]

theorem exitSt_eq (o : Option (Fin n → Fin n → Bool)) : exitSt (w + 1) n d c o = ext w (exitNB d c o) := by
  rcases o with _ | H <;> simp only [exitSt, exitNB, topSt] <;> rw [nb_zero, ext_append, extY_zero]

theorem clsSt_eq (Θ : FullParams) (v : RegNode n) (h : Θ.nodeType d v = .fbFallback) :
    clsSt w Θ n d c v = ext w (clsNB v d c) := by
  unfold clsSt clsNB nodeSt topSt
  rw [h, nb_two, ext_append, extY_single]
  show Function.update (Fin.append _ 0) (Fin.natAdd 14 0) 2 = _
  rw [ap_uR]

end States

end

end FullParams

end RegularSampling

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-! ### The leaf -/

section Leaf

variable (Θ : FullParams)

theorem attemptBody_fb {n d : ℕ} {v : RegNode n} (h : Θ.nodeType d v = .fbFallback) :
    attemptBody (Θ.programs n d) v =
      Rand.bind (Rand.loop (pAbs (resDS d v) v)) fun o => Rand.pure (Sum.inr o) := by
  have ht : (Θ.programs n d).isTerminal v = true := by simp [programs, h, NodeType.isFormula]
  unfold attemptBody
  rw [if_pos ht]
  show Rand.bind (Θ.termProg d v) _ = _
  have : Θ.termProg d v = Rand.loop (Rand.map (fun o => o.map v.fill |>.map some) (resDS d v).fbGraph) := by
    unfold termProg; rw [h]
  rw [this]; rfl

/-- **The FB-fallback leaf.** -/
theorem fb_leaf_proof (e : ℕ) (he : 60 ≤ e) :
    ∃ w₀, ∀ w ≥ w₀, ∃ R : RS (14 + (w + 1)), ∀ k, ∃ K : Polynomial ℕ,
      PartSpec w Θ e R (fun t => t = .fbFallback) k K := by
  refine ⟨117, fun w hw => ⟨fbPart.rename (emb w hw), fun k => ?_⟩⟩
  obtain ⟨K, hK⟩ := Kpart_poly k e
  refine ⟨K, ?_⟩
  intro n d hd _ c hc v hvis hU hsel
  have hdn : d ≤ n := by omega
  have hv := Θ.visitable_consistent d hvis
  have hne : (v.completions d).Nonempty := by
    have hU' : 0 < Θ.Ureal d v := by
      unfold FullParams.U at hU; exact ENNReal.ofReal_pos.1 hU
    unfold Ureal at hU'; rw [hsel] at hU'
    have hU2 : (0 : ℝ) < ((v.completions d).card : ℝ) := hU'
    exact Finset.card_pos.1 (by exact_mod_cast hU2)
  have hgr := NodeBound.graphs_nonempty hv hne
  have h0 := impl_fbNB v d c hdn hc hgr k 0 (by omega : 54 ≤ e)
  have h1 := Impl.rename (emb_inj w hw) k 0 fbPart (ext w (clsNB v d c)) (q := _) (F := Sum.elim (nodeNB (n := n) d c) (exitNB d c))
    (by rw [mszOut_emb, ext_comp]; exact h0)
  rw [clsSt_eq w d c Θ v hsel, attemptBody_fb Θ hsel]
  refine (Impl.congr_F h1 fun x => ?_).mono (hK n d c v hdn hc)
  rcases x with v' | o
  · simp only [Sum.elim_inl, merge_emb, nodeSt_eq w d c v']
  · simp only [Sum.elim_inr, merge_emb, exitSt_eq w d c o]

end Leaf

end

end FullParams

end RegularSampling
