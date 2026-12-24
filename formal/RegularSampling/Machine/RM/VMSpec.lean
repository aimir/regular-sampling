/-
  M5, layer LV: specifications of VM programs on the stacks that matter. `Spec P pre f n s`: on every stack
  satisfying `pre`, the program ends in `f vs` (a point mass) within `n vs` steps in space `s vs`, i.e. at cost at
  most `n vs · W (s vs)`. Closed under sequencing, branching and loops on an invariant; the fold template
  `Spec.foldTop` runs a body for each bit of the top item.
-/
import RegularSampling.Machine.RM.VMIns
import RegularSampling.Machine.RM.DetOn

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-- `P` maps every stack satisfying `pre` to `f vs`, within `n vs` steps, in space `s vs`. -/
def Spec (P : VCode) (pre : VS → Prop) (f : VS → VS) (n s : VS → ℕ) : Prop :=
  DetOn P pre f fun vs => ((n vs * W (s vs) : ℕ) : ℝ≥0∞)

namespace Spec

variable {P P₁ P₂ : VCode} {pre pre₁ pre₂ : VS → Prop} {f f₁ f₂ : VS → VS} {n n₁ n₂ s s₁ s₂ : VS → ℕ}

theorem of_vdet {F : VS → VS} {N S : VS → ℕ} (h : VDet P F N S) (pre : VS → Prop) : Spec P pre F N S :=
  DetOn.of_detA h pre

theorem mono (h : Spec P pre f n s) {pre' : VS → Prop} {f' : VS → VS} {n' s' : VS → ℕ}
    (hpre : ∀ vs, pre' vs → pre vs) (hf : ∀ vs, pre' vs → f vs = f' vs) (hn : ∀ vs, pre' vs → n vs ≤ n' vs)
    (hs : ∀ vs, pre' vs → s vs ≤ s' vs) : Spec P pre' f' n' s' :=
  DetOn.mono h hpre hf fun vs hv => by
    have := Nat.mul_le_mul (hn vs hv) (W_mono (hs vs hv)); exact_mod_cast this

theorem seq (h₁ : Spec P₁ pre₁ f₁ n₁ s₁) (h₂ : Spec P₂ pre₂ f₂ n₂ s₂) (hp : ∀ vs, pre₁ vs → pre₂ (f₁ vs)) :
    Spec (.seq P₁ P₂) pre₁ (fun vs => f₂ (f₁ vs)) (fun vs => n₁ vs + n₂ (f₁ vs))
      (fun vs => max (s₁ vs) (s₂ (f₁ vs))) :=
  DetOn.mono (DetOn.seq h₁ h₂ hp) (fun _ h => h) (fun _ _ => rfl) fun vs _ => by
    have e1 := W_mono (le_max_left (s₁ vs) (s₂ (f₁ vs)))
    have e2 := W_mono (le_max_right (s₁ vs) (s₂ (f₁ vs)))
    have : n₁ vs * W (s₁ vs) + n₂ (f₁ vs) * W (s₂ (f₁ vs)) ≤
        (n₁ vs + n₂ (f₁ vs)) * W (max (s₁ vs) (s₂ (f₁ vs))) := by
      rw [add_mul]; exact add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2)
    exact_mod_cast this

theorem ite (k : Option (Option Bool) → Bool) (h₁ : Spec P₁ pre₁ f₁ n₁ s₁) (h₂ : Spec P₂ pre₂ f₂ n₂ s₂)
    (hp₁ : ∀ vs, pre vs → k (vhead vs) = true → pre₁ vs) (hp₂ : ∀ vs, pre vs → k (vhead vs) = false → pre₂ vs) :
    Spec (.ite _ _ (vmTest k) P₁ P₂) pre (fun vs => if k (vhead vs) then f₁ vs else f₂ vs)
      (fun vs => 1 + if k (vhead vs) then n₁ vs else n₂ vs)
      (fun vs => max (vsize vs) (if k (vhead vs) then s₁ vs else s₂ vs)) :=
  DetOn.mono (DetOn.ite _ _ (vmTest k) h₁ h₂ hp₁ hp₂) (fun _ h => h) (fun _ _ => rfl) fun vs _ => by
    have e0 := (U_le_W (vsize vs)).trans (W_mono (le_max_left (vsize vs)
      (if k (vhead vs) = true then s₁ vs else s₂ vs)))
    by_cases hk : k (vhead vs) = true
    · simp only [hk, if_true] at e0 ⊢
      have e1 := W_mono (le_max_right (vsize vs) (s₁ vs))
      have : U (vsize vs) + n₁ vs * W (s₁ vs) ≤ (1 + n₁ vs) * W (max (vsize vs) (s₁ vs)) := by
        rw [add_mul, one_mul]; exact add_le_add e0 (Nat.mul_le_mul_left _ e1)
      exact_mod_cast this
    · simp only [hk, Bool.false_eq_true, if_false] at e0 ⊢
      have e1 := W_mono (le_max_right (vsize vs) (s₂ vs))
      have : U (vsize vs) + n₂ vs * W (s₂ vs) ≤ (1 + n₂ vs) * W (max (vsize vs) (s₂ vs)) := by
        rw [add_mul, one_mul]; exact add_le_add e0 (Nat.mul_le_mul_left _ e1)
      exact_mod_cast this

/-- **Loops on an invariant**, with an explicit final state, step count `Nl` and space bound `Sl`. -/
theorem loop (k : Option (Option Bool) → Bool) (I : VS → Prop) {F : VS → VS} {N S : VS → ℕ}
    (h : Spec P (fun vs => I vs ∧ k (vhead vs) = true) F N S) (hI : ∀ vs, I vs → k (vhead vs) = true → I (F vs))
    (rank : VS → ℕ) (hrank : ∀ vs, I vs → k (vhead vs) = true → rank (F vs) < rank vs) (fin : VS → VS)
    (hfin : ∀ vs, I vs → fin vs = if k (vhead vs) then fin (F vs) else vs) (Nl Sl : VS → ℕ)
    (hN : ∀ vs, I vs → k (vhead vs) = true → 1 + N vs + Nl (F vs) ≤ Nl vs) (hN1 : ∀ vs, I vs → 1 ≤ Nl vs)
    (hS : ∀ vs, I vs → vsize vs ≤ Sl vs)
    (hS' : ∀ vs, I vs → k (vhead vs) = true → S vs ≤ Sl vs ∧ Sl (F vs) ≤ Sl vs) :
    Spec (.loop _ _ (vmTest k) P) I fin Nl Sl := by
  refine DetOn.loop _ _ (vmTest k) I h hI rank hrank fin hfin _ (fun vs hv => ?_)
  have e0 := (U_le_W (vsize vs)).trans (W_mono (hS vs hv))
  by_cases hk : k (vhead vs) = true
  · rw [if_pos hk]
    obtain ⟨h1, h2⟩ := hS' vs hv hk
    have e1 := W_mono h1
    have e2 := W_mono h2
    have : U (vsize vs) + (N vs * W (S vs) + Nl (F vs) * W (Sl (F vs))) ≤ Nl vs * W (Sl vs) := by
      calc _ ≤ W (Sl vs) + (N vs * W (Sl vs) + Nl (F vs) * W (Sl vs)) :=
            add_le_add e0 (add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2))
        _ = (1 + N vs + Nl (F vs)) * W (Sl vs) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (hN vs hv hk)
    exact_mod_cast this
  · rw [if_neg hk, add_zero]
    have : U (vsize vs) ≤ Nl vs * W (Sl vs) := e0.trans (Nat.le_mul_of_pos_left _ (hN1 vs hv))
    exact_mod_cast this

theorem progL (is : List Ins) (pre : VS → Prop) :
    Spec (RM.progL is) pre (runL is) (fun _ => is.length + 2) (spL is) := of_vdet (progL_det is) pre

theorem ins (i : Ins) (pre : VS → Prop) : Spec i.code pre i.sem (fun _ => 1) i.sp := of_vdet (Ins.det i) pre

end Spec

/-! ### The fold template with an invariant -/

/-- The bound on the fold's loop steps. -/
theorem foldN_rec (G : Bool → VS → VS) (β : Bool → ℕ → VS → ℕ) (b : Bool) (x : List Bool) (t : VS) :
    β b x.length t ≤ foldN G β (b :: x) t ∧ foldN G β x (G b t) ≤ foldN G β (b :: x) t :=
  ⟨le_max_left _ _, le_max_right _ _⟩

/-- **The fold template**: `foldTop B` on `x :: t` with `pre t`, where `B b` acts on `x' :: t'` (with `pre t'`) as
`G b` below the top item. -/
theorem Spec.foldTop (B : Bool → VCode) (pre : VS → Prop) (G : Bool → VS → VS) (β : Bool → ℕ → VS → ℕ)
    (σ : Bool → ℕ → VS → ℕ)
    (hB : ∀ b, Spec (B b) (fun vs => vs ≠ [] ∧ pre vs.tail) (fun vs => vs.headD [] :: G b vs.tail)
      (fun vs => β b (vs.headD []).length vs.tail) (fun vs => σ b (vs.headD []).length vs.tail))
    (hpre : ∀ b t, pre t → pre (G b t)) :
    Spec (foldTop B) (fun vs => vs ≠ [] ∧ pre vs.tail) (foldTopV G)
      (fun vs => ((vs.headD []).length + 1) * (foldN G β (vs.headD []) vs.tail + 4) + 1)
      (fun vs => foldS G σ (vs.headD []) vs.tail) := by
  set I : VS → Prop := fun vs => vs ≠ [] ∧ pre vs.tail with hIdef
  have hb1 := (Spec.ins Ins.tailB (fun vs => I vs ∧ kOne (vhead vs) = true)).seq (hB true) (fun vs hv => by
    obtain ⟨⟨hne, hp⟩, -⟩ := hv
    rcases vs with _ | ⟨x, t⟩
    · exact absurd rfl hne
    · rcases x with _ | ⟨c, x⟩ <;> exact ⟨by simp [Ins.sem], by simpa [Ins.sem] using hp⟩)
  have hb0 := (Spec.ins Ins.tailB (fun vs => I vs ∧ kOne (vhead vs) = false)).seq (hB false) (fun vs hv => by
    obtain ⟨⟨hne, hp⟩, -⟩ := hv
    rcases vs with _ | ⟨x, t⟩
    · exact absurd rfl hne
    · rcases x with _ | ⟨c, x⟩ <;> exact ⟨by simp [Ins.sem], by simpa [Ins.sem] using hp⟩)
  have hbody := Spec.ite (pre := fun vs => I vs ∧ kBit (vhead vs) = true) kOne hb1 hb0
    (fun vs hv hk => ⟨hv.1, hk⟩) (fun vs hv hk => ⟨hv.1, hk⟩)
  set finL : VS → VS := fun vs => match vs with | [] => [] | x :: t => [] :: x.foldl (fun t b => G b t) t
    with hfinL
  have hF : ∀ c x t, (if kOne (vhead ((c :: x) :: t)) = true then
      (Ins.tailB.sem ((c :: x) :: t)).headD [] :: G true (Ins.tailB.sem ((c :: x) :: t)).tail
      else (Ins.tailB.sem ((c :: x) :: t)).headD [] :: G false (Ins.tailB.sem ((c :: x) :: t)).tail) = x :: G c t := by
    intro c x t; cases c <;> simp [kOne, vhead, Ins.sem]
  have hloop := Spec.loop kBit I hbody
    (fun vs hv hk => by
      obtain ⟨hne, hp⟩ := hv
      rcases vs with _ | ⟨_ | ⟨c, x⟩, t⟩
      · exact absurd rfl hne
      · simp [kBit, vhead] at hk
      · rw [hF]; exact ⟨by simp, hpre c t hp⟩)
    (fun vs => (vs.headD []).length)
    (fun vs hv hk => by
      rcases vs with _ | ⟨_ | ⟨c, x⟩, t⟩
      · exact absurd rfl hv.1
      · simp [kBit, vhead] at hk
      · rw [hF]; simp)
    finL
    (fun vs hv => by
      rcases vs with _ | ⟨_ | ⟨c, x⟩, t⟩
      · exact absurd rfl hv.1
      · simp [kBit, vhead, hfinL]
      · rw [if_pos (by simp [kBit, vhead]), hF]; simp [hfinL])
    (fun vs => ((vs.headD []).length + 1) * (foldN G β (vs.headD []) vs.tail + 3))
    (fun vs => foldS G σ (vs.headD []) vs.tail)
    (fun vs hv hk => by
      rcases vs with _ | ⟨_ | ⟨c, x⟩, t⟩
      · exact absurd rfl hv.1
      · simp [kBit, vhead] at hk
      · rw [hF]
        obtain ⟨h1, h2⟩ := foldN_rec G β c x t
        have h3 : (if kOne (vhead ((c :: x) :: t)) = true then
            1 + β true ((Ins.tailB.sem ((c :: x) :: t)).headD []).length (Ins.tailB.sem ((c :: x) :: t)).tail
            else 1 + β false ((Ins.tailB.sem ((c :: x) :: t)).headD []).length (Ins.tailB.sem ((c :: x) :: t)).tail)
            = 1 + β c x.length t := by
          cases c <;> simp [kOne, vhead, Ins.sem]
        simp only [List.headD_cons, List.tail_cons, List.length_cons]
        rw [h3]
        have h4 := Nat.mul_le_mul_left (x.length + 1) (Nat.add_le_add_right h2 3)
        nlinarith)
    (fun vs hv => Nat.one_le_iff_ne_zero.mpr (by positivity))
    (fun vs hv => by
      rcases vs with _ | ⟨x, t⟩
      · exact absurd rfl hv.1
      · exact le_foldS G σ x t)
    (fun vs hv hk => by
      rcases vs with _ | ⟨_ | ⟨c, x⟩, t⟩
      · exact absurd rfl hv.1
      · simp [kBit, vhead] at hk
      · rw [hF]
        refine ⟨?_, by simp [foldS]⟩
        have h1 : (if kOne (vhead ((c :: x) :: t)) = true then max (Ins.tailB.sp ((c :: x) :: t))
            (σ true ((Ins.tailB.sem ((c :: x) :: t)).headD []).length (Ins.tailB.sem ((c :: x) :: t)).tail)
            else max (Ins.tailB.sp ((c :: x) :: t))
            (σ false ((Ins.tailB.sem ((c :: x) :: t)).headD []).length (Ins.tailB.sem ((c :: x) :: t)).tail)) =
            max (vsize ((c :: x) :: t)) (σ c x.length t) := by
          cases c <;> simp [kOne, vhead, Ins.sem, Ins.sp]
        simp only [List.headD_cons, List.tail_cons]
        rw [h1, foldS, vsize_cons]
        simp only [List.length_cons]
        omega)
  refine (hloop.seq (Spec.ins Ins.drop (fun _ => True)) (fun _ _ => trivial)).mono (fun _ h => h)
    (fun vs hv => ?_) (fun vs hv => ?_) (fun vs hv => ?_)
  · rcases vs with _ | ⟨x, t⟩
    · exact absurd rfl hv.1
    · simp [hfinL, Ins.sem, foldTopV]
  · rcases vs with _ | ⟨x, t⟩
    · exact absurd rfl hv.1
    · simp only [List.headD_cons, List.tail_cons]; nlinarith
  · rcases vs with _ | ⟨x, t⟩
    · exact absurd rfl hv.1
    · simp only [List.headD_cons, List.tail_cons, hfinL, Ins.sp]
      refine max_le le_rfl ?_
      have := foldS_fin G σ x t
      rw [vsize_cons, List.length_nil, zero_add, add_comm]; exact this

end

end RM

end RegularSampling
