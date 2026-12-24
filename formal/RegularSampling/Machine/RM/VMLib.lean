/-
  M5, layer LV: generic VM program templates.
  * `foldTop B`: consume the bits of the top item, running `B b` for each bit `b` on the rest of the stack (with the
    remaining bits still on top); the result is a left fold over the bits.
-/
import RegularSampling.Machine.RM.VMDet

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-! ### Folding over the bits of the top item -/

/-- The test "the top item is nonempty". -/
def kBit : Option (Option Bool) → Bool := fun o => o.any Option.isSome

/-- The test "the top item starts with `1`". -/
def kOne : Option (Option Bool) → Bool := fun o => o == some (some true)

/-- The fold's loop body: remove the first bit `b` of the top item, then run `B b`. -/
def foldBody (B : Bool → VCode) : VCode :=
  .ite _ _ (vmTest kOne) (.seq (.op _ _ tailBI) (B true)) (.seq (.op _ _ tailBI) (B false))

/-- **Fold over the top item**, then drop it. -/
def foldTop (B : Bool → VCode) : VCode := .seq (.loop _ _ (vmTest kBit) (foldBody B)) (.op _ _ dropI)

/-- The action of `foldTop` on value stacks. -/
def foldTopV (G : Bool → VS → VS) : VS → VS
  | [] => []
  | x :: t => x.foldl (fun t b => G b t) t

/-- The potential step bound along a fold. -/
def foldN (G : Bool → VS → VS) (β : Bool → VS → ℕ) : List Bool → VS → ℕ
  | [], _ => 0
  | b :: x, t => max (β b t) (foldN G β x (G b t))

theorem foldN_le (G : Bool → VS → VS) (β : Bool → VS → ℕ) (B : ℕ) :
    ∀ (x : List Bool) (t : VS), (∀ (i : ℕ) (b : Bool), i < x.length →
      β b ((x.take i).foldl (fun t b => G b t) t) ≤ B) → foldN G β x t ≤ B
  | [], _, _ => Nat.zero_le _
  | b :: x, t, h => by
    rw [foldN]
    refine max_le (by simpa using h 0 b (by simp)) (foldN_le G β B x (G b t) fun i b' hi => ?_)
    have := h (i + 1) b' (by simp; omega)
    simpa using this

/-- The potential space bound along a fold. -/
def foldS (G : Bool → VS → VS) (σ : Bool → VS → ℕ) : List Bool → VS → ℕ
  | [], t => vsize t + 1
  | b :: x, t => max (x.length + 2 + vsize t) (max (x.length + 1 + σ b t) (foldS G σ x (G b t)))

theorem le_foldS (G : Bool → VS → VS) (σ : Bool → VS → ℕ) :
    ∀ (x : List Bool) (t : VS), vsize (x :: t) ≤ foldS G σ x t
  | [], t => by simp [foldS, vsize_cons]; omega
  | b :: x, t => by rw [foldS, vsize_cons]; simp

theorem foldS_fin (G : Bool → VS → VS) (σ : Bool → VS → ℕ) :
    ∀ (x : List Bool) (t : VS), vsize (x.foldl (fun t b => G b t) t) + 1 ≤ foldS G σ x t
  | [], t => by simp [foldS]
  | b :: x, t => by
    rw [foldS, List.foldl_cons]
    exact (foldS_fin G σ x (G b t)).trans (le_max_of_le_right (le_max_right _ _))

theorem le_foldN (G : Bool → VS → VS) (β : Bool → VS → ℕ) (b : Bool) (x : List Bool) (t : VS) :
    β b t ≤ foldN G β (b :: x) t := le_max_left _ _

/-- **The fold template.** -/
theorem foldTop_spec (B : Bool → VCode) (FB : Bool → VS → VS) (NB SB : Bool → VS → ℕ)
    (hB : ∀ b, VDet (B b) (FB b) (NB b) (SB b)) (G : Bool → VS → VS) (hG : ∀ b x t, FB b (x :: t) = x :: G b t)
    (β σ : Bool → VS → ℕ) (hβ : ∀ b x t, NB b (x :: t) ≤ β b t) (hσ : ∀ b x t, SB b (x :: t) ≤ x.length + 1 + σ b t) :
    VDet (foldTop B) (foldTopV G)
      (fun vs => ((vs.headD []).length + 1) * (foldN G β (vs.headD []) vs.tail + 4) + 1)
      (fun vs => foldS G σ (vs.headD []) vs.tail) := by
  have hbody := VDet.ite kOne (VDet.tailB.seq (hB true)) (VDet.tailB.seq (hB false))
  set Fb := fun vs => if kOne (vhead vs) = true then FB true (tailBV vs) else FB false (tailBV vs) with hFb
  have hFcons : ∀ b x t, Fb ((b :: x) :: t) = x :: G b t := by
    intro b x t; cases b <;> simp [hFb, kOne, vhead, tailBV, hG]
  set rank : VS → ℕ := fun vs => (vs.headD []).length with hrankdef
  have hrank : ∀ vs, kBit (vhead vs) = true → rank (Fb vs) < rank vs := by
    intro vs hk
    rcases vs with _ | ⟨_ | ⟨b, x⟩, t⟩
    · simp [kBit, vhead] at hk
    · simp [kBit, vhead] at hk
    · rw [hFcons]; simp [hrankdef]
  set nb : VS → ℕ := fun vs => foldN G β (vs.headD []) vs.tail + 2 with hnb
  set sb : VS → ℕ := fun vs => match vs with | [] => 0 | x :: t => foldS G σ x t with hsb
  have hloop := VDet.while' kBit hbody rank hrank nb sb
    (fun vs => by rcases vs with _ | ⟨x, t⟩
                  · simp [vsize]
                  · exact le_foldS G σ x t)
    (fun vs hk => by
      rcases vs with _ | ⟨_ | ⟨b, x⟩, t⟩
      · simp [kBit, vhead] at hk
      · simp [kBit, vhead] at hk
      · rw [hFcons]
        refine ⟨?_, ?_, ?_, ?_⟩
        · have h1 := hβ b x t
          have h2 := le_foldN G β b x t
          cases b <;> simp [kOne, vhead, tailBV, hnb] at h1 h2 ⊢ <;> omega
        · have h1 := hσ b x t
          have h2 := le_foldS G σ (b :: x) t
          simp only [hsb, foldS] at h2 ⊢
          cases b <;> simp [kOne, vhead, tailBV, vsize_cons] at h1 h2 ⊢ <;> omega
        · simp [hnb, foldN]
        · simp [hsb, foldS])
  have hfin : ∀ (x : List Bool) (t : VS),
      loopFin (fun vs => kBit (vhead vs)) Fb rank hrank (x :: t) = [] :: x.foldl (fun t b => G b t) t := by
    intro x
    induction x with
    | nil => intro t; rw [loopFin_eq]; simp [kBit, vhead]
    | cons b x ih => intro t; rw [loopFin_eq, if_pos (by simp [kBit, vhead]), hFcons, ih]; rfl
  refine (VDet.congr (hloop.seq VDet.drop) (fun vs => ?_)).mono (fun vs => ?_) (fun vs => ?_)
  · rcases vs with _ | ⟨x, t⟩
    · rw [loopFin_eq]; simp [kBit, vhead, foldTopV]
    · rw [hfin]; rfl
  · rcases vs with _ | ⟨x, t⟩ <;> simp [hrankdef, hnb]
  · rcases vs with _ | ⟨x, t⟩
    · rw [loopFin_eq]; simp [kBit, vhead, hsb, foldS, vsize]
    · simp only [hsb, List.headD_cons, List.tail_cons]
      rw [hfin]
      refine max_le le_rfl ?_
      have := foldS_fin G σ x t
      rw [vsize_cons, List.length_nil, zero_add, add_comm]; exact this

end

end RM

end RegularSampling
