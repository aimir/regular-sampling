/-
  M5, layer LV: deterministic VM programs. `VDet P F N S`: on value stack `vs`, `P` ends in `F vs` after at most
  `N vs` VM steps, all at size at most `S vs`, so it costs at most `N vs · W (S vs)`. Closed under sequencing,
  branching on the head of the stack and loops; every primitive is one step at its own size.
-/
import RegularSampling.Machine.RM.VMPrim

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-- The cost unit of a VM step at size `V`. -/
def W (V : ℕ) : ℕ := 40 * (V + 1) * U (41 * (V + 1))

theorem W_mono {V V' : ℕ} (h : V ≤ V') : W V ≤ W V' := by
  unfold W
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (U_mono (by nlinarith))

theorem vk_le_W {c : ℕ} (hc : c ≤ 40) (vs : VS) : vk c vs ≤ W (vsize vs) := by
  unfold vk W
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hc) (U_mono (by nlinarith))

theorem U_le_W (V : ℕ) : U V ≤ W V := by
  unfold W
  have := U_mono (show V ≤ 41 * (V + 1) by omega)
  nlinarith

theorem vk_le_W_mul {c : ℕ} (hc : 1 ≤ c) (vs : VS) : vk c vs ≤ W (c * (vsize vs + 1)) := by
  unfold vk W
  refine Nat.mul_le_mul (by nlinarith) (U_mono (by nlinarith))

/-- Deterministic VM programs with step counts and space bounds. -/
def VDet (P : VCode) (F : VS → VS) (N S : VS → ℕ) : Prop :=
  DetA P F fun vs => ((N vs * W (S vs) : ℕ) : ℝ≥0∞)

namespace VDet

variable {P P₁ P₂ : VCode} {F F₁ F₂ : VS → VS} {N N₁ N₂ S S₁ S₂ : VS → ℕ}

theorem op {f : VS → VS} {κ : VS → ℕ} (impl : OpImpl VAbs VInvC f κ) (S : VS → ℕ) (hκ : ∀ vs, κ vs ≤ W (S vs)) :
    VDet (.op f κ impl) f (fun _ => 1) S :=
  DetA.congr (DetA.op f κ impl) (fun _ => rfl) (fun vs => by rw [one_mul]; exact_mod_cast hκ vs)

theorem seq (h₁ : VDet P₁ F₁ N₁ S₁) (h₂ : VDet P₂ F₂ N₂ S₂) :
    VDet (.seq P₁ P₂) (fun vs => F₂ (F₁ vs)) (fun vs => N₁ vs + N₂ (F₁ vs))
      (fun vs => max (S₁ vs) (S₂ (F₁ vs))) := by
  refine DetA.congr (DetA.seq h₁ h₂) (fun _ => rfl) (fun vs => ?_)
  have e1 := W_mono (le_max_left (S₁ vs) (S₂ (F₁ vs)))
  have e2 := W_mono (le_max_right (S₁ vs) (S₂ (F₁ vs)))
  have : N₁ vs * W (S₁ vs) + N₂ (F₁ vs) * W (S₂ (F₁ vs)) ≤
      (N₁ vs + N₂ (F₁ vs)) * W (max (S₁ vs) (S₂ (F₁ vs))) := by
    rw [add_mul]; exact add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2)
  exact_mod_cast this

theorem mono (h : VDet P F N S) {N' S' : VS → ℕ} (hN : ∀ vs, N vs ≤ N' vs) (hS : ∀ vs, S vs ≤ S' vs) :
    VDet P F N' S' :=
  DetA.congr h (fun _ => rfl) (fun vs => by
    have := Nat.mul_le_mul (hN vs) (W_mono (hS vs)); exact_mod_cast this)

theorem congr (h : VDet P F N S) {F' : VS → VS} (hF : ∀ vs, F vs = F' vs) : VDet P F' N S :=
  DetA.congr h hF (fun _ => le_rfl)

/-- Branching on the head of the value stack. -/
theorem ite (k : Option (Option Bool) → Bool) (h₁ : VDet P₁ F₁ N₁ S₁) (h₂ : VDet P₂ F₂ N₂ S₂) :
    VDet (.ite _ _ (vmTest k) P₁ P₂) (fun vs => if k (vhead vs) then F₁ vs else F₂ vs)
      (fun vs => 1 + if k (vhead vs) then N₁ vs else N₂ vs)
      (fun vs => max (vsize vs) (if k (vhead vs) then S₁ vs else S₂ vs)) := by
  refine DetA.congr (DetA.ite _ _ (vmTest k) h₁ h₂) (fun _ => rfl) (fun vs => ?_)
  have e0 := (U_le_W (vsize vs)).trans (W_mono (le_max_left (vsize vs)
    (if k (vhead vs) = true then S₁ vs else S₂ vs)))
  by_cases hk : k (vhead vs) = true
  · simp only [hk, if_true] at e0 ⊢
    have e1 := W_mono (le_max_right (vsize vs) (S₁ vs))
    have : U (vsize vs) + N₁ vs * W (S₁ vs) ≤ (1 + N₁ vs) * W (max (vsize vs) (S₁ vs)) := by
      rw [add_mul, one_mul]; exact add_le_add e0 (Nat.mul_le_mul_left _ e1)
    exact_mod_cast this
  · simp only [hk, Bool.false_eq_true, if_false] at e0 ⊢
    have e1 := W_mono (le_max_right (vsize vs) (S₂ vs))
    have : U (vsize vs) + N₂ vs * W (S₂ vs) ≤ (1 + N₂ vs) * W (max (vsize vs) (S₂ vs)) := by
      rw [add_mul, one_mul]; exact add_le_add e0 (Nat.mul_le_mul_left _ e1)
    exact_mod_cast this

/-- **Loops** on a head test, with an explicit final state, step count `Nl` and space bound `Sl`. -/
theorem loop (k : Option (Option Bool) → Bool) (h : VDet P F N S) (rank : VS → ℕ)
    (hrank : ∀ vs, k (vhead vs) = true → rank (F vs) < rank vs) (fin : VS → VS)
    (hfin : ∀ vs, fin vs = if k (vhead vs) then fin (F vs) else vs) (Nl Sl : VS → ℕ)
    (hN : ∀ vs, k (vhead vs) = true → 1 + N vs + Nl (F vs) ≤ Nl vs) (hN1 : ∀ vs, 1 ≤ Nl vs)
    (hS : ∀ vs, vsize vs ≤ Sl vs) (hS' : ∀ vs, k (vhead vs) = true → S vs ≤ Sl vs ∧ Sl (F vs) ≤ Sl vs) :
    VDet (.loop _ _ (vmTest k) P) fin Nl Sl := by
  refine DetA.loop _ _ (vmTest k) h rank hrank fin hfin _ (fun vs => ?_)
  have e0 := (U_le_W (vsize vs)).trans (W_mono (hS vs))
  by_cases hk : k (vhead vs) = true
  · rw [if_pos hk]
    obtain ⟨h1, h2⟩ := hS' vs hk
    have e1 := W_mono h1
    have e2 := W_mono h2
    have : U (vsize vs) + (N vs * W (S vs) + Nl (F vs) * W (Sl (F vs))) ≤ Nl vs * W (Sl vs) := by
      calc _ ≤ W (Sl vs) + (N vs * W (Sl vs) + Nl (F vs) * W (Sl vs)) :=
            add_le_add e0 (add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2))
        _ = (1 + N vs + Nl (F vs)) * W (Sl vs) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (hN vs hk)
    exact_mod_cast this
  · rw [if_neg hk, add_zero]
    have : U (vsize vs) ≤ Nl vs * W (Sl vs) := e0.trans (Nat.le_mul_of_pos_left _ (hN1 vs))
    exact_mod_cast this

/-! ### The primitives -/

theorem push (c : List Bool) : VDet (.op _ _ (pushItemI c)) (fun vs => c :: vs) (fun _ => 1)
    (fun vs => (c.length + 1) * (vsize vs + 1)) :=
  op _ _ (fun vs => vk_le_W_mul (by omega) vs)

theorem drop : VDet (.op _ _ dropI) List.tail (fun _ => 1) vsize := op _ _ (fun vs => vk_le_W (by norm_num) vs)

theorem dup : VDet (.op _ _ dupI) dupV (fun _ => 1) vsize := op _ _ (fun vs => vk_le_W (by norm_num) vs)

theorem swap : VDet (.op _ _ swapI) swapV (fun _ => 1) vsize := op _ _ (fun vs => vk_le_W (by norm_num) vs)

theorem append : VDet (.op _ _ appendI) appendV (fun _ => 1) vsize := op _ _ (fun vs => vk_le_W (by norm_num) vs)

theorem consB (b : Bool) : VDet (.op _ _ (consBI b)) (consBV b) (fun _ => 1) vsize :=
  op _ _ (fun vs => vk_le_W (by norm_num) vs)

theorem tailB : VDet (.op _ _ tailBI) tailBV (fun _ => 1) vsize := op _ _ (fun vs => vk_le_W (by norm_num) vs)

theorem rev : VDet (.op _ _ revI) revV (fun _ => 1) vsize := op _ _ (fun vs => vk_le_W (by norm_num) vs)

theorem roll (k : ℕ) : VDet (.op _ _ (rollI k)) (rollV k) (fun _ => 1) (fun vs => 30 * (k + 1) * (vsize vs + 1)) :=
  op _ _ (fun vs => vk_le_W_mul (by omega) vs)

theorem bury (k : ℕ) : VDet (.op _ _ (buryI k)) (buryV k) (fun _ => 1) (fun vs => 30 * (k + 1) * (vsize vs + 1)) :=
  op _ _ (fun vs => vk_le_W_mul (by omega) vs)

/-- **While loops with non-increasing bounds.** `nb` bounds the body's steps and `sb` the space, both
non-increasing along the loop; the loop takes at most `(rank + 1)(nb + 2)` steps in space `sb`. -/
theorem while' (k : Option (Option Bool) → Bool) (h : VDet P F N S) (rank : VS → ℕ)
    (hrank : ∀ vs, k (vhead vs) = true → rank (F vs) < rank vs) (nb sb : VS → ℕ)
    (hS0 : ∀ vs, vsize vs ≤ sb vs)
    (hb : ∀ vs, k (vhead vs) = true → N vs ≤ nb vs ∧ S vs ≤ sb vs ∧ nb (F vs) ≤ nb vs ∧ sb (F vs) ≤ sb vs) :
    VDet (.loop _ _ (vmTest k) P) (loopFin (fun vs => k (vhead vs)) F rank hrank)
      (fun vs => (rank vs + 1) * (nb vs + 2)) sb := by
  refine loop k h rank hrank _ (fun vs => loopFin_eq _ F rank hrank vs) _ _ (fun vs hk => ?_)
    (fun vs => by nlinarith) hS0 (fun vs hk => ⟨(hb vs hk).2.1, (hb vs hk).2.2.2⟩)
  obtain ⟨h1, -, h3, -⟩ := hb vs hk
  have h4 := hrank vs hk
  have : rank (F vs) + 1 ≤ rank vs := h4
  calc 1 + N vs + (rank (F vs) + 1) * (nb (F vs) + 2) ≤ 1 + nb vs + (rank (F vs) + 1) * (nb vs + 2) := by
        gcongr
    _ ≤ (rank vs + 1) * (nb vs + 2) := by nlinarith

end VDet

end

end RM

end RegularSampling
