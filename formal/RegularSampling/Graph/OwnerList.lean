/-
  The points' owners of a degree sequence, as a list of naturals built vertex by vertex: `ownL inR y J` lists
  `y j` copies of each residual `j < J`. `ownerList_val`: the configuration model's owner list is `ownL … n`.
-/
import RegularSampling.Graph.Switchings

namespace RegularSampling

/-- `y j` copies of each `j < J` with `inR j`. -/
def ownL (inR : ℕ → Bool) (y : ℕ → ℕ) (J : ℕ) : List ℕ :=
  (List.range J).flatMap fun j => if inR j then List.replicate (y j) j else []

theorem ownL_succ (inR : ℕ → Bool) (y : ℕ → ℕ) (J : ℕ) :
    ownL inR y (J + 1) = ownL inR y J ++ (if inR J then List.replicate (y J) J else []) := by
  simp [ownL, List.range_succ, List.flatMap_append]

theorem length_ownL_succ (inR : ℕ → Bool) (y : ℕ → ℕ) (J : ℕ) :
    (ownL inR y (J + 1)).length = (ownL inR y J).length + if inR J then y J else 0 := by
  rw [ownL_succ]; split_ifs <;> simp

theorem flatMap_filter_eq {α β : Type} (p : α → Bool) (g : α → List β) (l : List α) :
    (l.filter p).flatMap g = l.flatMap fun x => if p x then g x else [] := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases h : p x <;> simp [List.filter_cons, h, ih]

namespace DegSeq

variable {n : ℕ} (D : DegSeq n)

/-- Membership in `R`, on `ℕ`. -/
def inRN (j : ℕ) : Bool := decide (∃ h : j < n, (⟨j, h⟩ : Fin n) ∈ D.R)

/-- The degrees, on `ℕ` (`0` beyond `n`). -/
def yN (j : ℕ) : ℕ := if h : j < n then D.y ⟨j, h⟩ else 0

theorem sort_map_val : (D.R.sort (· ≤ ·)).map Fin.val = (List.range n).filter D.inRN := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ ?_ fun x => ?_
  · exact List.Pairwise.map _ (fun a b h => h) (Finset.sortedLT_sort D.R).pairwise
  · exact (List.pairwise_lt_range).filter _
  · simp only [List.mem_map, Finset.mem_sort, List.mem_filter, List.mem_range, inRN, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j.2, j.2, hj⟩
    · rintro ⟨h, _, hj⟩; exact ⟨⟨x, h⟩, hj, rfl⟩

/-- **The owners' list** on `ℕ`. -/
theorem ownerList_val : D.ownerList.map Fin.val = ownL D.inRN D.yN n := by
  rw [ownerList, List.map_flatMap]
  have : ∀ j : Fin n, (List.replicate (D.y j) j).map Fin.val = (fun x => List.replicate (D.yN x) x) j.val := by
    intro j; simp [yN, j.2]
  simp_rw [this]
  rw [← List.flatMap_map (fun j : Fin n => j.val) (fun x => List.replicate (D.yN x) x), sort_map_val,
    flatMap_filter_eq]
  rfl

theorem M_eq_length : D.M = (ownL D.inRN D.yN n).length := by
  rw [← ownerList_val, List.length_map]; rfl

/-- The owner of a point, from the list. -/
theorem owner_val (p : Fin D.M) : (D.owner p : ℕ) = (ownL D.inRN D.yN n).getD p 0 := by
  have h := congrArg (fun l => l.getD p 0) (ownerList_val D)
  rw [← h]
  have hp : (p : ℕ) < (D.ownerList.map Fin.val).length := by simp only [List.length_map]; exact p.2
  rw [List.getD_eq_getElem _ _ hp]
  simp [owner]; rfl

end DegSeq

end RegularSampling
