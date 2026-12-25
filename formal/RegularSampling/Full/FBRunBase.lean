/-
  M5, switching samplers: the register file of the FB part of the node body.

  Five blocks, `nb t x a p s`: the node's 14 top registers `t`, eight extra registers `x` (`eS`), the setup's 24
  registers `a` (`sS`), the uniform pairing's 16 registers `p` (`dS`) and the switching step's 70 registers `s` (`uS`).
  Programs on the setup, pairing and step registers lift by renaming through `AB`, `PB`, `SB`.
-/
import RegularSampling.Full.FBLoop
import RegularSampling.Full.FBSetupNode
import RegularSampling.Full.FBPair
import RegularSampling.Full.RSTop

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

/-! ### Two blocks -/

section Ap
variable {m k : ℕ} (u : Fin m → ℕ) (v : Fin k → ℕ) (c : ℕ)

theorem ap_uL (i : Fin m) : Function.update (Fin.append u v) (Fin.castAdd k i) c = Fin.append (Function.update u i c) v := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left]
    by_cases h : j = i
    · subst h; simp
    · rw [Function.update_of_ne (fun e => h (Fin.castAdd_injective _ _ e)), Function.update_of_ne h, Fin.append_left]
  · rw [Function.update_of_ne (fun e => by simp [Fin.ext_iff] at e; omega), Fin.append_right, Fin.append_right]

theorem ap_uR (i : Fin k) : Function.update (Fin.append u v) (Fin.natAdd m i) c = Fin.append u (Function.update v i c) := by
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Function.update_of_ne (fun e => by simp [Fin.ext_iff] at e; omega), Fin.append_left, Fin.append_left]
  · rw [Fin.append_right]
    by_cases h : j = i
    · subst h; simp
    · rw [Function.update_of_ne (fun e => h (Fin.natAdd_injective _ _ e)), Function.update_of_ne h, Fin.append_right]

theorem msz_ap_le : msz (Fin.append u v) ≤ max (msz u) (msz v) := by
  refine RM.msz_le_of _ _ fun j => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left]; exact le_max_of_le_left (size_le_msz u j)
  · rw [Fin.append_right]; exact le_max_of_le_right (size_le_msz v j)

end Ap

theorem size_le_mszOut {a b : ℕ} {f : Fin a → Fin b} (τ : Fin b → ℕ) {j : Fin b} (hj : ∀ i, f i ≠ j) :
    Nat.size (τ j) ≤ mszOut f τ := by
  classical
  unfold mszOut
  refine le_trans ?_ (Finset.le_sup (Finset.mem_univ j))
  rw [if_neg (fun ⟨i, hi⟩ => hj i hi)]

theorem mszOut_le_of {a b : ℕ} {f : Fin a → Fin b} (τ : Fin b → ℕ) {W : ℕ}
    (h : ∀ j, (∀ i, f i ≠ j) → Nat.size (τ j) ≤ W) : mszOut f τ ≤ W := by
  classical
  unfold mszOut
  refine Finset.sup_le fun j _ => ?_
  split_ifs with hj
  · exact Nat.zero_le _
  · exact h j (fun i hi => hj ⟨i, hi⟩)

/-! ### Five blocks -/

/-- The FB part's register count. -/
abbrev NB : ℕ := 14 + (8 + (24 + (16 + NU)))

/-- The FB part's registers. -/
def nb (t : Fin 14 → ℕ) (x : Fin 8 → ℕ) (a : Fin 24 → ℕ) (p : Fin 16 → ℕ) (s : Fin NU → ℕ) : Fin NB → ℕ :=
  Fin.append t (Fin.append x (Fin.append a (Fin.append p s)))

abbrev TB (i : Fin 14) : Fin NB := Fin.castAdd _ i
abbrev QB (i : Fin 8) : Fin NB := Fin.natAdd 14 (Fin.castAdd _ i)
abbrev AB (i : Fin 24) : Fin NB := Fin.natAdd 14 (Fin.natAdd 8 (Fin.castAdd _ i))
abbrev PB (i : Fin 16) : Fin NB := Fin.natAdd 14 (Fin.natAdd 8 (Fin.natAdd 24 (Fin.castAdd _ i)))
abbrev SB (i : Fin NU) : Fin NB := Fin.natAdd 14 (Fin.natAdd 8 (Fin.natAdd 24 (Fin.natAdd 16 i)))

section nbLemmas
variable (t : Fin 14 → ℕ) (x : Fin 8 → ℕ) (a : Fin 24 → ℕ) (p : Fin 16 → ℕ) (s : Fin NU → ℕ) (c : ℕ)

@[simp] theorem nb_TB (i : Fin 14) : nb t x a p s (TB i) = t i := by simp [nb]
@[simp] theorem nb_QB (i : Fin 8) : nb t x a p s (QB i) = x i := by simp [nb]
@[simp] theorem nb_AB (i : Fin 24) : nb t x a p s (AB i) = a i := by simp [nb]
@[simp] theorem nb_PB (i : Fin 16) : nb t x a p s (PB i) = p i := by simp [nb]
@[simp] theorem nb_SB (i : Fin NU) : nb t x a p s (SB i) = s i := by simp [nb]

@[simp] theorem nb_uTB (i : Fin 14) : Function.update (nb t x a p s) (TB i) c = nb (Function.update t i c) x a p s := by
  simp only [nb, TB, ap_uL]
@[simp] theorem nb_uQB (i : Fin 8) : Function.update (nb t x a p s) (QB i) c = nb t (Function.update x i c) a p s := by
  simp only [nb, QB, ap_uL, ap_uR]
@[simp] theorem nb_uAB (i : Fin 24) : Function.update (nb t x a p s) (AB i) c = nb t x (Function.update a i c) p s := by
  simp only [nb, AB, ap_uL, ap_uR]
@[simp] theorem nb_uPB (i : Fin 16) : Function.update (nb t x a p s) (PB i) c = nb t x a (Function.update p i c) s := by
  simp only [nb, PB, ap_uL, ap_uR]
@[simp] theorem nb_uSB (i : Fin NU) : Function.update (nb t x a p s) (SB i) c = nb t x a p (Function.update s i c) := by
  simp only [nb, SB, ap_uR]

theorem msz_nb_le {W : ℕ} (ht : msz t ≤ W) (hx : msz x ≤ W) (ha : msz a ≤ W) (hp : msz p ≤ W) (hs : msz s ≤ W) :
    msz (nb t x a p s) ≤ W := by
  unfold nb
  refine (msz_ap_le _ _).trans (max_le ht ?_)
  refine (msz_ap_le _ _).trans (max_le hx ?_)
  refine (msz_ap_le _ _).trans (max_le ha ?_)
  exact (msz_ap_le _ _).trans (max_le hp hs)

theorem AB_inj : Function.Injective AB := fun i j h => by simpa [Fin.ext_iff] using h
theorem PB_inj : Function.Injective PB := fun i j h => by simpa [Fin.ext_iff] using h
theorem SB_inj : Function.Injective SB := fun i j h => by simpa [Fin.ext_iff] using h

theorem nb_comp_AB : nb t x a p s ∘ AB = a := funext fun i => nb_AB t x a p s i
theorem nb_comp_PB : nb t x a p s ∘ PB = p := funext fun i => nb_PB t x a p s i
theorem nb_comp_SB : nb t x a p s ∘ SB = s := funext fun i => nb_SB t x a p s i

/-- The blocks cover the register file. -/
theorem nb_cases (P : Fin NB → Prop) (h1 : ∀ i, P (TB i)) (h2 : ∀ i, P (QB i)) (h3 : ∀ i, P (AB i))
    (h4 : ∀ i, P (PB i)) (h5 : ∀ i, P (SB i)) (j : Fin NB) : P j := by
  refine Fin.addCases (fun j => h1 j) (fun j => ?_) j
  refine Fin.addCases (fun j => h2 j) (fun j => ?_) j
  refine Fin.addCases (fun j => h3 j) (fun j => ?_) j
  exact Fin.addCases (fun j => h4 j) (fun j => h5 j) j

theorem QB_ne_AB (i : Fin 8) (j : Fin 24) : AB j ≠ QB i := by simp [Fin.ext_iff]; omega
theorem TB_ne_AB (i : Fin 14) (j : Fin 24) : AB j ≠ TB i := by simp [Fin.ext_iff]; omega
theorem PB_ne_AB (i : Fin 16) (j : Fin 24) : AB j ≠ PB i := by simp [Fin.ext_iff]; omega
theorem SB_ne_AB (i : Fin NU) (j : Fin 24) : AB j ≠ SB i := by simp [Fin.ext_iff]; omega
theorem TB_ne_PB (i : Fin 14) (j : Fin 16) : PB j ≠ TB i := by simp [Fin.ext_iff]; omega
theorem QB_ne_PB (i : Fin 8) (j : Fin 16) : PB j ≠ QB i := by simp [Fin.ext_iff]; omega
theorem AB_ne_PB (i : Fin 24) (j : Fin 16) : PB j ≠ AB i := by simp [Fin.ext_iff]; omega
theorem SB_ne_PB (i : Fin NU) (j : Fin 16) : PB j ≠ SB i := by simp [Fin.ext_iff]; omega
theorem TB_ne_SB (i : Fin 14) (j : Fin NU) : SB j ≠ TB i := by simp [Fin.ext_iff]; omega
theorem QB_ne_SB (i : Fin 8) (j : Fin NU) : SB j ≠ QB i := by simp [Fin.ext_iff]; omega
theorem AB_ne_SB (i : Fin 24) (j : Fin NU) : SB j ≠ AB i := by simp [Fin.ext_iff]; omega
theorem PB_ne_SB (i : Fin 16) (j : Fin NU) : SB j ≠ PB i := by simp [Fin.ext_iff]; omega

theorem merge_AB (a' : Fin 24 → ℕ) : merge AB (nb t x a p s) a' = nb t x a' p s := by
  refine merge_eq_of AB_inj _ _ _ (fun i => nb_AB _ _ _ _ _ i) (fun j hj => ?_)
  revert hj
  refine nb_cases (fun j => (∀ i, AB i ≠ j) → nb t x a' p s j = nb t x a p s j) (fun i _ => ?_) (fun i _ => ?_)
    (fun i h => absurd rfl (h i)) (fun i _ => ?_) (fun i _ => ?_) j <;> simp

theorem merge_PB (p' : Fin 16 → ℕ) : merge PB (nb t x a p s) p' = nb t x a p' s := by
  refine merge_eq_of PB_inj _ _ _ (fun i => nb_PB _ _ _ _ _ i) (fun j hj => ?_)
  revert hj
  refine nb_cases (fun j => (∀ i, PB i ≠ j) → nb t x a p' s j = nb t x a p s j) (fun i _ => ?_) (fun i _ => ?_)
    (fun i _ => ?_) (fun i h => absurd rfl (h i)) (fun i _ => ?_) j <;> simp

theorem merge_SB (s' : Fin NU → ℕ) : merge SB (nb t x a p s) s' = nb t x a p s' := by
  refine merge_eq_of SB_inj _ _ _ (fun i => nb_SB _ _ _ _ _ i) (fun j hj => ?_)
  revert hj
  refine nb_cases (fun j => (∀ i, SB i ≠ j) → nb t x a p s' j = nb t x a p s j) (fun i _ => ?_) (fun i _ => ?_)
    (fun i _ => ?_) (fun i _ => ?_) (fun i h => absurd rfl (h i)) j <;> simp

theorem mszOut_AB_le {W : ℕ} (ht : msz t ≤ W) (hx : msz x ≤ W) (hp : msz p ≤ W) (hs : msz s ≤ W) :
    mszOut AB (nb t x a p s) ≤ W := by
  refine mszOut_le_of _ fun j hj => ?_
  revert hj
  refine nb_cases (fun j => (∀ i, AB i ≠ j) → Nat.size (nb t x a p s j) ≤ W) (fun i _ => ?_) (fun i _ => ?_)
    (fun i h => absurd rfl (h i)) (fun i _ => ?_) (fun i _ => ?_) j
  · rw [nb_TB]; exact (size_le_msz _ _).trans ht
  · rw [nb_QB]; exact (size_le_msz _ _).trans hx
  · rw [nb_PB]; exact (size_le_msz _ _).trans hp
  · rw [nb_SB]; exact (size_le_msz _ _).trans hs

theorem mszOut_PB_le {W : ℕ} (ht : msz t ≤ W) (hx : msz x ≤ W) (ha : msz a ≤ W) (hs : msz s ≤ W) :
    mszOut PB (nb t x a p s) ≤ W := by
  refine mszOut_le_of _ fun j hj => ?_
  revert hj
  refine nb_cases (fun j => (∀ i, PB i ≠ j) → Nat.size (nb t x a p s j) ≤ W) (fun i _ => ?_) (fun i _ => ?_)
    (fun i _ => ?_) (fun i h => absurd rfl (h i)) (fun i _ => ?_) j
  · rw [nb_TB]; exact (size_le_msz _ _).trans ht
  · rw [nb_QB]; exact (size_le_msz _ _).trans hx
  · rw [nb_AB]; exact (size_le_msz _ _).trans ha
  · rw [nb_SB]; exact (size_le_msz _ _).trans hs

theorem mszOut_SB_le {W : ℕ} (ht : msz t ≤ W) (hx : msz x ≤ W) (ha : msz a ≤ W) (hp : msz p ≤ W) :
    mszOut SB (nb t x a p s) ≤ W := by
  refine mszOut_le_of _ fun j hj => ?_
  revert hj
  refine nb_cases (fun j => (∀ i, SB i ≠ j) → Nat.size (nb t x a p s j) ≤ W) (fun i _ => ?_) (fun i _ => ?_)
    (fun i _ => ?_) (fun i _ => ?_) (fun i h => absurd rfl (h i)) j
  · rw [nb_TB]; exact (size_le_msz _ _).trans ht
  · rw [nb_QB]; exact (size_le_msz _ _).trans hx
  · rw [nb_AB]; exact (size_le_msz _ _).trans ha
  · rw [nb_PB]; exact (size_le_msz _ _).trans hp

end nbLemmas

/-! ### Lifting runs and implementations -/

section Lift
variable {t : Fin 14 → ℕ} {x : Fin 8 → ℕ} {a : Fin 24 → ℕ} {p : Fin 16 → ℕ} {s : Fin NU → ℕ}

theorem LS.Run.liftAB {r : LS 24} {a' : Fin 24 → ℕ} {S W : ℕ} (h : LS.Run r a a' S W) (ht : msz t ≤ W)
    (hx : msz x ≤ W) (hp : msz p ≤ W) (hs : msz s ≤ W) : LS.Run (r.rename AB) (nb t x a p s) (nb t x a' p s) S W := by
  have h' := LS.Run.rename AB_inj (τ := nb t x a p s) (by rw [nb_comp_AB]; exact h) (mszOut_AB_le _ _ _ _ _ ht hx hp hs)
  rwa [merge_AB] at h'

theorem LS.Run.liftPB {r : LS 16} {p' : Fin 16 → ℕ} {S W : ℕ} (h : LS.Run r p p' S W) (ht : msz t ≤ W)
    (hx : msz x ≤ W) (ha : msz a ≤ W) (hs : msz s ≤ W) : LS.Run (r.rename PB) (nb t x a p s) (nb t x a p' s) S W := by
  have h' := LS.Run.rename PB_inj (τ := nb t x a p s) (by rw [nb_comp_PB]; exact h) (mszOut_PB_le _ _ _ _ _ ht hx ha hs)
  rwa [merge_PB] at h'

theorem LS.Run.liftSB {r : LS NU} {s' : Fin NU → ℕ} {S W : ℕ} (h : LS.Run r s s' S W) (ht : msz t ≤ W)
    (hx : msz x ≤ W) (ha : msz a ≤ W) (hp : msz p ≤ W) : LS.Run (r.rename SB) (nb t x a p s) (nb t x a p s') S W := by
  have h' := LS.Run.rename SB_inj (τ := nb t x a p s) (by rw [nb_comp_SB]; exact h) (mszOut_SB_le _ _ _ _ _ ht hx ha hp)
  rwa [merge_SB] at h'

theorem Impl.liftPB {α : Type} {e : ℕ} (k b₀ : ℕ) (r : RS 16) {q : Rand α} {F : α → Fin 16 → ℕ} {K : ℝ≥0∞}
    (h : Impl (r.den k (max b₀ (mszOut PB (nb t x a p s))) p) q F K e) :
    Impl ((r.rename PB).den k b₀ (nb t x a p s)) q (fun y => nb t x a (F y) s) K e := by
  have h' := Impl.rename PB_inj k b₀ r (nb t x a p s) (by rw [nb_comp_PB]; exact h)
  simpa only [merge_PB] using h'

theorem Impl.liftSB {α : Type} {e : ℕ} (k b₀ : ℕ) (r : RS NU) {q : Rand α} {F : α → Fin NU → ℕ} {K : ℝ≥0∞}
    (h : Impl (r.den k (max b₀ (mszOut SB (nb t x a p s))) s) q F K e) :
    Impl ((r.rename SB).den k b₀ (nb t x a p s)) q (fun y => nb t x a p (F y)) K e := by
  have h' := Impl.rename SB_inj k b₀ r (nb t x a p s) (by rw [nb_comp_SB]; exact h)
  simpa only [merge_SB] using h'

end Lift

/-- The extra registers of the FB part: the type code, the outer loop's flag, the cap `J`, the number of residual vertices, and the output loop's index, power, bit and a temporary. -/
def eS (ty go cap mm q pw bt tm : ℕ) : Fin 8 → ℕ := ![ty, go, cap, mm, q, pw, bt, tm]

section eSLemmas
variable (ty go cap mm q pw bt tm v : ℕ)
@[simp] theorem eS_0 : eS ty go cap mm q pw bt tm 0 = ty := rfl
@[simp] theorem eS_1 : eS ty go cap mm q pw bt tm 1 = go := rfl
@[simp] theorem eS_2 : eS ty go cap mm q pw bt tm 2 = cap := rfl
@[simp] theorem eS_3 : eS ty go cap mm q pw bt tm 3 = mm := rfl
@[simp] theorem eS_4 : eS ty go cap mm q pw bt tm 4 = q := rfl
@[simp] theorem eS_5 : eS ty go cap mm q pw bt tm 5 = pw := rfl
@[simp] theorem eS_6 : eS ty go cap mm q pw bt tm 6 = bt := rfl
@[simp] theorem eS_7 : eS ty go cap mm q pw bt tm 7 = tm := rfl
@[simp] theorem eS_u0 : Function.update (eS ty go cap mm q pw bt tm) 0 v = eS v go cap mm q pw bt tm := by
  funext j; fin_cases j <;> rfl
@[simp] theorem eS_u1 : Function.update (eS ty go cap mm q pw bt tm) 1 v = eS ty v cap mm q pw bt tm := by
  funext j; fin_cases j <;> rfl
@[simp] theorem eS_u2 : Function.update (eS ty go cap mm q pw bt tm) 2 v = eS ty go v mm q pw bt tm := by
  funext j; fin_cases j <;> rfl
@[simp] theorem eS_u3 : Function.update (eS ty go cap mm q pw bt tm) 3 v = eS ty go cap v q pw bt tm := by
  funext j; fin_cases j <;> rfl
@[simp] theorem eS_u4 : Function.update (eS ty go cap mm q pw bt tm) 4 v = eS ty go cap mm v pw bt tm := by
  funext j; fin_cases j <;> rfl
@[simp] theorem eS_u5 : Function.update (eS ty go cap mm q pw bt tm) 5 v = eS ty go cap mm q v bt tm := by
  funext j; fin_cases j <;> rfl
@[simp] theorem eS_u6 : Function.update (eS ty go cap mm q pw bt tm) 6 v = eS ty go cap mm q pw v tm := by
  funext j; fin_cases j <;> rfl
@[simp] theorem eS_u7 : Function.update (eS ty go cap mm q pw bt tm) 7 v = eS ty go cap mm q pw bt v := by
  funext j; fin_cases j <;> rfl
end eSLemmas

end

end FullParams

end RegularSampling
