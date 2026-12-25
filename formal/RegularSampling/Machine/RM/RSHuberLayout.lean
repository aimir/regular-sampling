/-
  M5, random LOOP components: the layout of Huber's phase.

  A phase's state is `Fin.append (reg h ph pq gc tm) σ`: the walk's 22 variables `h`, the phase fields `ph`
  (`εₙ, ε_d`, loop flag, output), the coin `R`'s 11 variables `pq` (`powRS`), Euclid's 3 variables `gc` (`gcdRS`),
  4 temporaries `tm`, and the base coin's variables `σ`. Sub-programs run on their regions by renaming; this file
  gives the reads, updates and merges of the nested `Fin.append`s.
-/
import RegularSampling.Machine.RM.RSHuberLoop

namespace RegularSampling
namespace RM
open scoped ENNReal
open RegularSampling.Rand
noncomputable section
namespace Comp

/-! ### `Fin.append`: updates, merges and compositions -/

section AppendGen
variable {m n : ℕ}

theorem merge_castAdd (h h' : Fin m → ℕ) (σ : Fin n → ℕ) :
    merge (Fin.castAdd n) (Fin.append h σ) h' = Fin.append h' σ := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [merge_apply (Fin.castAdd_injective m n)]; simp
  · rw [merge_apply_of]
    · simp
    · intro i' e; exact absurd e (by simp [Fin.ext_iff]; omega)

theorem merge_natAdd (h : Fin m → ℕ) (σ σ' : Fin n → ℕ) :
    merge (Fin.natAdd m) (Fin.append h σ) σ' = Fin.append h σ' := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [merge_apply_of]
    · simp
    · intro i' e; exact absurd e (by simp [Fin.ext_iff]; omega)
  · rw [merge_apply (Fin.natAdd_injective _ _)]; simp

theorem update_append_castAdd (h : Fin m → ℕ) (σ : Fin n → ℕ) (j : Fin m) (x : ℕ) :
    Function.update (Fin.append h σ) (Fin.castAdd n j) x = Fin.append (Function.update h j x) σ := by
  funext t
  refine Fin.addCases (fun i => ?_) (fun i => ?_) t
  · by_cases hij : i = j
    · subst hij; simp
    · rw [Function.update_of_ne (by simp [Fin.ext_iff, Fin.val_ne_of_ne hij])]; simp [Function.update_of_ne hij]
  · rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega)]; simp

theorem update_append_natAdd (h : Fin m → ℕ) (σ : Fin n → ℕ) (j : Fin n) (x : ℕ) :
    Function.update (Fin.append h σ) (Fin.natAdd m j) x = Fin.append h (Function.update σ j x) := by
  funext t
  refine Fin.addCases (fun i => ?_) (fun i => ?_) t
  · rw [Function.update_of_ne (by simp [Fin.ext_iff]; omega)]; simp
  · by_cases hij : i = j
    · subst hij; simp
    · rw [Function.update_of_ne (by simp [Fin.ext_iff, Fin.val_ne_of_ne hij])]; simp [Function.update_of_ne hij]

theorem append_comp_castAdd' (h : Fin m → ℕ) (σ : Fin n → ℕ) : Fin.append h σ ∘ Fin.castAdd n = h := by
  funext j; simp

theorem append_comp_natAdd' (h : Fin m → ℕ) (σ : Fin n → ℕ) : Fin.append h σ ∘ Fin.natAdd m = σ := by
  funext j; simp

theorem mszOut_castAdd_le (h : Fin m → ℕ) (σ : Fin n → ℕ) : mszOut (Fin.castAdd n) (Fin.append h σ) ≤ msz σ := by
  unfold mszOut
  refine Finset.sup_le fun j _ => ?_
  split_ifs with hj
  · exact Nat.zero_le _
  · refine Fin.addCases (motive := fun j => ¬ (∃ i, Fin.castAdd n i = j) → Nat.size (Fin.append h σ j) ≤ msz σ)
      (fun i hi => absurd ⟨i, rfl⟩ hi) (fun i _ => ?_) j hj
    simp only [Fin.append_right]; exact size_le_msz σ i

theorem mszOut_natAdd_le (h : Fin m → ℕ) (σ : Fin n → ℕ) : mszOut (Fin.natAdd m) (Fin.append h σ) ≤ msz h := by
  unfold mszOut
  refine Finset.sup_le fun j _ => ?_
  split_ifs with hj
  · exact Nat.zero_le _
  · refine Fin.addCases (motive := fun j => ¬ (∃ i, Fin.natAdd m i = j) → Nat.size (Fin.append h σ j) ≤ msz h)
      (fun i _ => ?_) (fun i hi => absurd ⟨i, rfl⟩ hi) j hj
    simp only [Fin.append_left]; exact size_le_msz h i

/-- A list of programs in sequence. -/
def lseq {n : ℕ} : List (LS n) → LS n
  | [] => .skip
  | [s] => s
  | s :: t => .seq s (lseq t)

end AppendGen

/-! ### The phase region -/

/-- The phase region's size after the walk's 22 variables: phase fields, coin, Euclid, temporaries. -/
abbrev PR : ℕ := 4 + (11 + (3 + 4))

/-- The phase region. -/
def reg (h : Fin 22 → ℕ) (ph : Fin 4 → ℕ) (pq : Fin 11 → ℕ) (gc : Fin 3 → ℕ) (tm : Fin 4 → ℕ) :
    Fin (22 + PR) → ℕ :=
  Fin.append h (Fin.append ph (Fin.append pq (Fin.append gc tm)))

def vW (j : Fin 22) : Fin (22 + PR) := Fin.castAdd PR j
def vP (j : Fin 4) : Fin (22 + PR) := Fin.natAdd 22 (Fin.castAdd (11 + (3 + 4)) j)
def vQ : Fin 11 → Fin (22 + PR) := Fin.natAdd 22 ∘ Fin.natAdd 4 ∘ Fin.castAdd (3 + 4)
def vG : Fin 3 → Fin (22 + PR) := Fin.natAdd 22 ∘ Fin.natAdd 4 ∘ Fin.natAdd 11 ∘ Fin.castAdd 4
def vT (j : Fin 4) : Fin (22 + PR) := Fin.natAdd 22 (Fin.natAdd 4 (Fin.natAdd 11 (Fin.natAdd 3 j)))

theorem vQ_inj : Function.Injective vQ :=
  (Fin.natAdd_injective _ _).comp ((Fin.natAdd_injective _ _).comp (Fin.castAdd_injective _ _))
theorem vG_inj : Function.Injective vG :=
  (Fin.natAdd_injective _ _).comp ((Fin.natAdd_injective _ _).comp
    ((Fin.natAdd_injective _ _).comp (Fin.castAdd_injective _ _)))

section Reg
variable (h : Fin 22 → ℕ) (ph : Fin 4 → ℕ) (pq : Fin 11 → ℕ) (gc : Fin 3 → ℕ) (tm : Fin 4 → ℕ) (x : ℕ)

@[simp] theorem reg_vW (j : Fin 22) : reg h ph pq gc tm (vW j) = h j := by
  simp only [reg, vW, Fin.append_left]
@[simp] theorem reg_vP (j : Fin 4) : reg h ph pq gc tm (vP j) = ph j := by
  simp only [reg, vP, Fin.append_left, Fin.append_right]
@[simp] theorem reg_vQ (j : Fin 11) : reg h ph pq gc tm (vQ j) = pq j := by
  simp only [reg, vQ, Function.comp, Fin.append_left, Fin.append_right]
@[simp] theorem reg_vG (j : Fin 3) : reg h ph pq gc tm (vG j) = gc j := by
  simp only [reg, vG, Function.comp, Fin.append_left, Fin.append_right]
@[simp] theorem reg_vT (j : Fin 4) : reg h ph pq gc tm (vT j) = tm j := by
  simp only [reg, vT, Fin.append_left, Fin.append_right]

@[simp] theorem reg_uW (j : Fin 22) :
    Function.update (reg h ph pq gc tm) (vW j) x = reg (Function.update h j x) ph pq gc tm := by
  simp only [reg, vW, update_append_castAdd]
@[simp] theorem reg_uP (j : Fin 4) :
    Function.update (reg h ph pq gc tm) (vP j) x = reg h (Function.update ph j x) pq gc tm := by
  simp only [reg, vP, update_append_natAdd, update_append_castAdd]
@[simp] theorem reg_uQ (j : Fin 11) :
    Function.update (reg h ph pq gc tm) (vQ j) x = reg h ph (Function.update pq j x) gc tm := by
  simp only [reg, vQ, Function.comp, update_append_natAdd, update_append_castAdd]
@[simp] theorem reg_uG (j : Fin 3) :
    Function.update (reg h ph pq gc tm) (vG j) x = reg h ph pq (Function.update gc j x) tm := by
  simp only [reg, vG, Function.comp, update_append_natAdd, update_append_castAdd]
@[simp] theorem reg_uT (j : Fin 4) :
    Function.update (reg h ph pq gc tm) (vT j) x = reg h ph pq gc (Function.update tm j x) := by
  simp only [reg, vT, update_append_natAdd]

theorem merge_vQ (pq' : Fin 11 → ℕ) : merge vQ (reg h ph pq gc tm) pq' = reg h ph pq' gc tm := by
  unfold vQ reg
  rw [merge_comp_map (Fin.natAdd_injective _ _) ((Fin.natAdd_injective _ _).comp (Fin.castAdd_injective _ _)),
    append_comp_natAdd', merge_comp_map (Fin.natAdd_injective _ _) (Fin.castAdd_injective _ _), append_comp_natAdd',
    merge_castAdd, merge_natAdd, merge_natAdd]

theorem merge_vG (gc' : Fin 3 → ℕ) : merge vG (reg h ph pq gc tm) gc' = reg h ph pq gc' tm := by
  unfold vG reg
  rw [merge_comp_map (Fin.natAdd_injective _ _)
      ((Fin.natAdd_injective _ _).comp ((Fin.natAdd_injective _ _).comp (Fin.castAdd_injective _ _))),
    append_comp_natAdd', merge_comp_map (Fin.natAdd_injective _ _)
      ((Fin.natAdd_injective _ _).comp (Fin.castAdd_injective _ _)), append_comp_natAdd',
    merge_comp_map (Fin.natAdd_injective _ _) (Fin.castAdd_injective _ _), append_comp_natAdd',
    merge_castAdd, merge_natAdd, merge_natAdd, merge_natAdd]

theorem reg_comp_vQ : reg h ph pq gc tm ∘ vQ = pq := by funext j; simp
theorem reg_comp_vG : reg h ph pq gc tm ∘ vG = gc := by funext j; simp

end Reg

/-! ### The whole state: the region, then the base coin's variables -/

section Whole
variable {ab : ℕ}

/-- The walk (with the base coin) inside the phase. -/
def wMap (ab : ℕ) : Fin (22 + ab) → Fin (22 + PR + ab) :=
  Fin.addCases (fun j => Fin.castAdd ab (vW j)) (fun j => Fin.natAdd (22 + PR) j)

theorem wMap_val (x : Fin (22 + ab)) :
    ((wMap ab x : Fin (22 + PR + ab)) : ℕ) = if (x : ℕ) < 22 then (x : ℕ) else (x : ℕ) + PR := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) x
  · simp [wMap, vW]
  · simp only [wMap, Fin.addCases_right, Fin.val_natAdd]
    rw [if_neg (by omega)]; omega

theorem wMap_inj : Function.Injective (wMap ab) := by
  intro x y hxy
  have h := congrArg Fin.val hxy
  rw [wMap_val, wMap_val] at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- The coin's region in the phase. -/
def qMap (ab : ℕ) : Fin 11 → Fin (22 + PR + ab) := Fin.castAdd ab ∘ vQ
/-- Euclid's region in the phase. -/
def gMap (ab : ℕ) : Fin 3 → Fin (22 + PR + ab) := Fin.castAdd ab ∘ vG

theorem qMap_inj : Function.Injective (qMap ab) := (Fin.castAdd_injective _ _).comp vQ_inj
theorem gMap_inj : Function.Injective (gMap ab) := (Fin.castAdd_injective _ _).comp vG_inj

variable (h : Fin 22 → ℕ) (ph : Fin 4 → ℕ) (pq : Fin 11 → ℕ) (gc : Fin 3 → ℕ) (tm : Fin 4 → ℕ) (σ : Fin ab → ℕ)

theorem append_comp_wMap : Fin.append (reg h ph pq gc tm) σ ∘ wMap ab = Fin.append h σ := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [wMap]

theorem merge_wMap (h' : Fin 22 → ℕ) (σ' : Fin ab → ℕ) :
    merge (wMap ab) (Fin.append (reg h ph pq gc tm) σ) (Fin.append h' σ') = Fin.append (reg h' ph pq gc tm) σ' := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · -- inside the region
    by_cases hw : ∃ t, vW t = i
    · obtain ⟨t, rfl⟩ := hw
      have : (Fin.castAdd ab (vW t) : Fin (22 + PR + ab)) = wMap ab (Fin.castAdd ab t) := by simp [wMap]
      rw [this, merge_apply wMap_inj]; simp [wMap]
    · rw [merge_apply_of]
      · simp only [Fin.append_left]
        unfold reg
        revert hw
        refine Fin.addCases (fun a ha => absurd ⟨a, rfl⟩ ha) (fun a _ => ?_) i
        simp only [Fin.append_right]
      · intro t ht
        refine Fin.addCases (motive := fun t => wMap ab t ≠ Fin.castAdd ab i) (fun a => ?_) (fun a => ?_) t ht
        · intro e; apply hw; refine ⟨a, ?_⟩; simpa [wMap] using e
        · intro e; simp [wMap, Fin.ext_iff] at e; omega
  · have : (Fin.natAdd (22 + PR) i : Fin (22 + PR + ab)) = wMap ab (Fin.natAdd 22 i) := by simp [wMap]
    conv_lhs => rw [this, merge_apply wMap_inj]
    simp

theorem append_comp_qMap : Fin.append (reg h ph pq gc tm) σ ∘ qMap ab = pq := by
  funext j; simp [qMap]

theorem merge_qMap (pq' : Fin 11 → ℕ) :
    merge (qMap ab) (Fin.append (reg h ph pq gc tm) σ) pq' = Fin.append (reg h ph pq' gc tm) σ := by
  unfold qMap
  rw [merge_comp_map (Fin.castAdd_injective _ _) vQ_inj, append_comp_castAdd', merge_vQ, merge_castAdd]

theorem append_comp_gMap : Fin.append (reg h ph pq gc tm) σ ∘ gMap ab = gc := by
  funext j; simp [gMap]

theorem merge_gMap (gc' : Fin 3 → ℕ) :
    merge (gMap ab) (Fin.append (reg h ph pq gc tm) σ) gc' = Fin.append (reg h ph pq gc' tm) σ := by
  unfold gMap
  rw [merge_comp_map (Fin.castAdd_injective _ _) vG_inj, append_comp_castAdd', merge_vG, merge_castAdd]

end Whole

end Comp
end
end RM
end RegularSampling
