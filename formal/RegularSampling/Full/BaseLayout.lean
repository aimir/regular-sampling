/-
  Lemma BASE on the machine: the register layout of the BASE part.

  The state is `bstate t g a k`: the node's 14 top registers `t`, the global block `g` (`gS`: the type register, the
  residual count and arrays, the table and the loop registers of the counting rounds and of the unranking), an
  auxiliary block `a` of 12 registers (the residual-degree program's registers, later the uniform index's), and the
  scratch block `k` (`kS`: the registers of the decoding, child, code and lookup subroutines, which only read and
  write this block).
-/
import RegularSampling.Full.FBRunBase
import RegularSampling.Full.BaseNode

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp

noncomputable section

abbrev GN : ℕ := 28
abbrev KN : ℕ := 27

/-- The BASE part's register count. -/
abbrev NBB : ℕ := 14 + (GN + (12 + KN))

/-- The BASE part's registers. -/
def bstate (t : Fin 14 → ℕ) (g : Fin GN → ℕ) (a : Fin 12 → ℕ) (k : Fin KN → ℕ) : Fin NBB → ℕ :=
  Fin.append t (Fin.append g (Fin.append a k))

abbrev TX (i : Fin 14) : Fin NBB := Fin.castAdd _ i
abbrev GX (i : Fin GN) : Fin NBB := Fin.natAdd 14 (Fin.castAdd _ i)
abbrev AX (i : Fin 12) : Fin NBB := Fin.natAdd 14 (Fin.natAdd GN (Fin.castAdd _ i))
abbrev KX (i : Fin KN) : Fin NBB := Fin.natAdd 14 (Fin.natAdd GN (Fin.natAdd 12 i))

section bstLemmas
variable (t : Fin 14 → ℕ) (g : Fin GN → ℕ) (a : Fin 12 → ℕ) (k : Fin KN → ℕ) (c : ℕ)

@[simp] theorem bstate_TR (i : Fin 14) : bstate t g a k (TX i) = t i := by simp [bstate]
@[simp] theorem bstate_GR (i : Fin GN) : bstate t g a k (GX i) = g i := by simp [bstate]
@[simp] theorem bstate_AR (i : Fin 12) : bstate t g a k (AX i) = a i := by simp [bstate]
@[simp] theorem bstate_KR (i : Fin KN) : bstate t g a k (KX i) = k i := by simp [bstate]

@[simp] theorem bstate_uTR (i : Fin 14) : Function.update (bstate t g a k) (TX i) c = bstate (Function.update t i c) g a k := by
  simp only [bstate, TX, ap_uL]
@[simp] theorem bstate_uGR (i : Fin GN) : Function.update (bstate t g a k) (GX i) c = bstate t (Function.update g i c) a k := by
  simp only [bstate, GX, ap_uL, ap_uR]
@[simp] theorem bstate_uAR (i : Fin 12) : Function.update (bstate t g a k) (AX i) c = bstate t g (Function.update a i c) k := by
  simp only [bstate, AX, ap_uL, ap_uR]
@[simp] theorem bstate_uKR (i : Fin KN) : Function.update (bstate t g a k) (KX i) c = bstate t g a (Function.update k i c) := by
  simp only [bstate, KX, ap_uR]

theorem msz_bstate_le {W : ℕ} (ht : msz t ≤ W) (hg : msz g ≤ W) (ha : msz a ≤ W) (hk : msz k ≤ W) :
    msz (bstate t g a k) ≤ W := by
  unfold bstate
  refine (msz_ap_le _ _).trans (max_le ht ?_)
  refine (msz_ap_le _ _).trans (max_le hg ?_)
  exact (msz_ap_le _ _).trans (max_le ha hk)

theorem AR_inj : Function.Injective AX := fun i j h => by simpa [Fin.ext_iff] using h

theorem bstate_comp_AR : bstate t g a k ∘ AX = a := funext fun i => bstate_AR t g a k i

theorem merge_AR (a' : Fin 12 → ℕ) : merge AX (bstate t g a k) a' = bstate t g a' k := by
  refine merge_eq_of AR_inj _ _ _ (fun i => bstate_AR _ _ _ _ i) (fun j hj => ?_)
  revert hj
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · intro _; simp [bstate]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · intro _; simp [bstate]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · intro hj; exact absurd rfl (hj j)
  · intro _; simp [bstate]

theorem mszOut_AR_le {W : ℕ} (ht : msz t ≤ W) (hg : msz g ≤ W) (hk : msz k ≤ W) : mszOut AX (bstate t g a k) ≤ W := by
  refine mszOut_le_of _ fun j hj => ?_
  revert hj
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · intro _; simp only [bstate, Fin.append_left]; exact (size_le_msz t j).trans ht
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · intro _; simp only [bstate, Fin.append_left, Fin.append_right]; exact (size_le_msz g j).trans hg
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · intro hj; exact absurd rfl (hj j)
  · intro _; simp only [bstate, Fin.append_right]; exact (size_le_msz k j).trans hk

/-- **Lifting a run on the auxiliary block.** -/
theorem LS.Run.liftA {r : LS 12} {a' : Fin 12 → ℕ} {S W : ℕ} (h : LS.Run r a a' S W) (ht : msz t ≤ W)
    (hg : msz g ≤ W) (hk : msz k ≤ W) : LS.Run (r.rename AX) (bstate t g a k) (bstate t g a' k) S W := by
  have h' := LS.Run.rename AR_inj (τ := bstate t g a k) (by rw [bstate_comp_AR]; exact h) (mszOut_AR_le t g a k ht hg hk)
  rwa [merge_AR] at h'

end bstLemmas

/-- The global block: type, residual count and vector base, positions and degrees, setup registers, cell base, number of codes, table, round, number of masks, code and its power, sum, mask, rank, current degrees and positions, edges, found flag, selected mask, weight, edge registers. -/
def gS (ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv : ℕ) : Fin 28 → ℕ := ![ty, m, BW, P, Y, pj, pw, ir, BT, q4, T, jr, nm, cd, pcd, acc, mask, rk, Yr, Pr, Hreg, fd, sel, wv, p0, ps, ms, pv]

section gSLemmas
variable (ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv v : ℕ)
@[simp] theorem gS_0 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 0 = ty := rfl
@[simp] theorem gS_1 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 1 = m := rfl
@[simp] theorem gS_2 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 2 = BW := rfl
@[simp] theorem gS_3 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 3 = P := rfl
@[simp] theorem gS_4 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 4 = Y := rfl
@[simp] theorem gS_5 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 5 = pj := rfl
@[simp] theorem gS_6 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 6 = pw := rfl
@[simp] theorem gS_7 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 7 = ir := rfl
@[simp] theorem gS_8 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 8 = BT := rfl
@[simp] theorem gS_9 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 9 = q4 := rfl
@[simp] theorem gS_10 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 10 = T := rfl
@[simp] theorem gS_11 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 11 = jr := rfl
@[simp] theorem gS_12 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 12 = nm := rfl
@[simp] theorem gS_13 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 13 = cd := rfl
@[simp] theorem gS_14 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 14 = pcd := rfl
@[simp] theorem gS_15 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 15 = acc := rfl
@[simp] theorem gS_16 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 16 = mask := rfl
@[simp] theorem gS_17 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 17 = rk := rfl
@[simp] theorem gS_18 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 18 = Yr := rfl
@[simp] theorem gS_19 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 19 = Pr := rfl
@[simp] theorem gS_20 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 20 = Hreg := rfl
@[simp] theorem gS_21 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 21 = fd := rfl
@[simp] theorem gS_22 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 22 = sel := rfl
@[simp] theorem gS_23 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 23 = wv := rfl
@[simp] theorem gS_24 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 24 = p0 := rfl
@[simp] theorem gS_25 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 25 = ps := rfl
@[simp] theorem gS_26 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 26 = ms := rfl
@[simp] theorem gS_27 : gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv 27 = pv := rfl
@[simp] theorem gS_u0 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 0 v = gS v m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u1 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 1 v = gS ty v BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u2 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 2 v = gS ty m v P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u3 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 3 v = gS ty m BW v Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u4 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 4 v = gS ty m BW P v pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u5 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 5 v = gS ty m BW P Y v pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u6 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 6 v = gS ty m BW P Y pj v ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u7 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 7 v = gS ty m BW P Y pj pw v BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u8 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 8 v = gS ty m BW P Y pj pw ir v q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u9 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 9 v = gS ty m BW P Y pj pw ir BT v T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u10 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 10 v = gS ty m BW P Y pj pw ir BT q4 v jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u11 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 11 v = gS ty m BW P Y pj pw ir BT q4 T v nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u12 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 12 v = gS ty m BW P Y pj pw ir BT q4 T jr v cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u13 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 13 v = gS ty m BW P Y pj pw ir BT q4 T jr nm v pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u14 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 14 v = gS ty m BW P Y pj pw ir BT q4 T jr nm cd v acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u15 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 15 v = gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd v mask rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u16 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 16 v = gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc v rk Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u17 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 17 v = gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask v Yr Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u18 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 18 v = gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk v Pr Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u19 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 19 v = gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr v Hreg fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u20 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 20 v = gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr v fd sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u21 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 21 v = gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg v sel wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u22 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 22 v = gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd v wv p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u23 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 23 v = gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel v p0 ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u24 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 24 v = gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv v ps ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u25 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 25 v = gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 v ms pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u26 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 26 v = gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps v pv := by
  funext j; fin_cases j <;> rfl
@[simp] theorem gS_u27 : Function.update (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) 27 v = gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms v := by
  funext j; fin_cases j <;> rfl
end gSLemmas

theorem msz_gS_le {V : ℕ} {ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv : ℕ}
    (h : ∀ x ∈ [ty, m, BW, P, Y, pj, pw, ir, BT, q4, T, jr, nm, cd, pcd, acc, mask, rk, Yr, Pr, Hreg, fd, sel, wv, p0, ps, ms, pv], x ≤ V) : msz (gS ty m BW P Y pj pw ir BT q4 T jr nm cd pcd acc mask rk Yr Pr Hreg fd sel wv p0 ps ms pv) ≤ Nat.size V := by
  apply msz_le_size_of_le
  intro k'
  fin_cases k' <;> simp only [gS] <;> exact h _ (by simp)

/-- The scratch block: vector base, `m`, child length, decoded vector, mask, decoding registers, child registers, code registers, lookup registers, power registers. -/
def kS (kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 : ℕ) : Fin 27 → ℕ := ![kBW, km, kk, Wv, mk, cs, z, len, pw2, x0, xs, cnt, bad, Z, pz, bt, xx, vd, cc, vv, p2, zs, tv, tp, e1, q1, q2]

section kSLemmas
variable (kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 v : ℕ)
@[simp] theorem kS_0 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 0 = kBW := rfl
@[simp] theorem kS_1 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 1 = km := rfl
@[simp] theorem kS_2 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 2 = kk := rfl
@[simp] theorem kS_3 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 3 = Wv := rfl
@[simp] theorem kS_4 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 4 = mk := rfl
@[simp] theorem kS_5 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 5 = cs := rfl
@[simp] theorem kS_6 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 6 = z := rfl
@[simp] theorem kS_7 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 7 = len := rfl
@[simp] theorem kS_8 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 8 = pw2 := rfl
@[simp] theorem kS_9 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 9 = x0 := rfl
@[simp] theorem kS_10 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 10 = xs := rfl
@[simp] theorem kS_11 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 11 = cnt := rfl
@[simp] theorem kS_12 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 12 = bad := rfl
@[simp] theorem kS_13 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 13 = Z := rfl
@[simp] theorem kS_14 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 14 = pz := rfl
@[simp] theorem kS_15 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 15 = bt := rfl
@[simp] theorem kS_16 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 16 = xx := rfl
@[simp] theorem kS_17 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 17 = vd := rfl
@[simp] theorem kS_18 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 18 = cc := rfl
@[simp] theorem kS_19 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 19 = vv := rfl
@[simp] theorem kS_20 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 20 = p2 := rfl
@[simp] theorem kS_21 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 21 = zs := rfl
@[simp] theorem kS_22 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 22 = tv := rfl
@[simp] theorem kS_23 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 23 = tp := rfl
@[simp] theorem kS_24 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 24 = e1 := rfl
@[simp] theorem kS_25 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 25 = q1 := rfl
@[simp] theorem kS_26 : kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 26 = q2 := rfl
@[simp] theorem kS_u0 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 0 v = kS v km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u1 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 1 v = kS kBW v kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u2 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 2 v = kS kBW km v Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u3 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 3 v = kS kBW km kk v mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u4 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 4 v = kS kBW km kk Wv v cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u5 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 5 v = kS kBW km kk Wv mk v z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u6 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 6 v = kS kBW km kk Wv mk cs v len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u7 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 7 v = kS kBW km kk Wv mk cs z v pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u8 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 8 v = kS kBW km kk Wv mk cs z len v x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u9 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 9 v = kS kBW km kk Wv mk cs z len pw2 v xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u10 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 10 v = kS kBW km kk Wv mk cs z len pw2 x0 v cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u11 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 11 v = kS kBW km kk Wv mk cs z len pw2 x0 xs v bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u12 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 12 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt v Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u13 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 13 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad v pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u14 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 14 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z v bt xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u15 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 15 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz v xx vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u16 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 16 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt v vd cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u17 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 17 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx v cc vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u18 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 18 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd v vv p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u19 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 19 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc v p2 zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u20 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 20 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv v zs tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u21 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 21 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 v tv tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u22 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 22 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs v tp e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u23 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 23 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv v e1 q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u24 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 24 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp v q1 q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u25 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 25 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 v q2 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem kS_u26 : Function.update (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) 26 v = kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 v := by
  funext j; fin_cases j <;> rfl
end kSLemmas

theorem msz_kS_le {V : ℕ} {kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2 : ℕ}
    (h : ∀ x ∈ [kBW, km, kk, Wv, mk, cs, z, len, pw2, x0, xs, cnt, bad, Z, pz, bt, xx, vd, cc, vv, p2, zs, tv, tp, e1, q1, q2], x ≤ V) : msz (kS kBW km kk Wv mk cs z len pw2 x0 xs cnt bad Z pz bt xx vd cc vv p2 zs tv tp e1 q1 q2) ≤ Nat.size V := by
  apply msz_le_size_of_le
  intro k'
  fin_cases k' <;> simp only [kS] <;> exact h _ (by simp)

/-- The auxiliary block. -/
def aX (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ) : Fin 12 → ℕ := ![a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11]

section aXLemmas
variable (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 v : ℕ)
@[simp] theorem aX_0 : aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 0 = a0 := rfl
@[simp] theorem aX_1 : aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 1 = a1 := rfl
@[simp] theorem aX_2 : aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 2 = a2 := rfl
@[simp] theorem aX_3 : aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 3 = a3 := rfl
@[simp] theorem aX_4 : aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 4 = a4 := rfl
@[simp] theorem aX_5 : aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 5 = a5 := rfl
@[simp] theorem aX_6 : aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 6 = a6 := rfl
@[simp] theorem aX_7 : aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 7 = a7 := rfl
@[simp] theorem aX_8 : aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 8 = a8 := rfl
@[simp] theorem aX_9 : aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 9 = a9 := rfl
@[simp] theorem aX_10 : aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 10 = a10 := rfl
@[simp] theorem aX_11 : aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 11 = a11 := rfl
@[simp] theorem aX_u0 : Function.update (aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 0 v = aX v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem aX_u1 : Function.update (aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 1 v = aX a0 v a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem aX_u2 : Function.update (aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 2 v = aX a0 a1 v a3 a4 a5 a6 a7 a8 a9 a10 a11 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem aX_u3 : Function.update (aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 3 v = aX a0 a1 a2 v a4 a5 a6 a7 a8 a9 a10 a11 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem aX_u4 : Function.update (aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 4 v = aX a0 a1 a2 a3 v a5 a6 a7 a8 a9 a10 a11 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem aX_u5 : Function.update (aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 5 v = aX a0 a1 a2 a3 a4 v a6 a7 a8 a9 a10 a11 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem aX_u6 : Function.update (aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 6 v = aX a0 a1 a2 a3 a4 a5 v a7 a8 a9 a10 a11 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem aX_u7 : Function.update (aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 7 v = aX a0 a1 a2 a3 a4 a5 a6 v a8 a9 a10 a11 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem aX_u8 : Function.update (aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 8 v = aX a0 a1 a2 a3 a4 a5 a6 a7 v a9 a10 a11 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem aX_u9 : Function.update (aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 9 v = aX a0 a1 a2 a3 a4 a5 a6 a7 a8 v a10 a11 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem aX_u10 : Function.update (aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 10 v = aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 v a11 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem aX_u11 : Function.update (aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) 11 v = aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 v := by
  funext j; fin_cases j <;> rfl
end aXLemmas

theorem msz_aX_le {V : ℕ} {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 : ℕ}
    (h : ∀ x ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11], x ≤ V) : msz (aX a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11) ≤ Nat.size V := by
  apply msz_le_size_of_le
  intro k'
  fin_cases k' <;> simp only [aX] <;> exact h _ (by simp)

syntax (name := bsimpStx) "bsimp" (ppSpace Lean.Parser.Tactic.location)? : tactic
macro_rules
  | `(tactic| bsimp $[$loc]?) => `(tactic| simp only [bstate_TR, bstate_GR, bstate_AR, bstate_KR, bstate_uTR, bstate_uGR, bstate_uAR, bstate_uKR, gS_0, gS_u0, gS_1, gS_u1, gS_2, gS_u2, gS_3, gS_u3, gS_4, gS_u4, gS_5, gS_u5, gS_6, gS_u6, gS_7, gS_u7, gS_8, gS_u8, gS_9, gS_u9, gS_10, gS_u10, gS_11, gS_u11, gS_12, gS_u12, gS_13, gS_u13, gS_14, gS_u14, gS_15, gS_u15, gS_16, gS_u16, gS_17, gS_u17, gS_18, gS_u18, gS_19, gS_u19, gS_20, gS_u20, gS_21, gS_u21, gS_22, gS_u22, gS_23, gS_u23, gS_24, gS_u24, gS_25, gS_u25, gS_26, gS_u26, gS_27, gS_u27, kS_0, kS_u0, kS_1, kS_u1, kS_2, kS_u2, kS_3, kS_u3, kS_4, kS_u4, kS_5, kS_u5, kS_6, kS_u6, kS_7, kS_u7, kS_8, kS_u8, kS_9, kS_u9, kS_10, kS_u10, kS_11, kS_u11, kS_12, kS_u12, kS_13, kS_u13, kS_14, kS_u14, kS_15, kS_u15, kS_16, kS_u16, kS_17, kS_u17, kS_18, kS_u18, kS_19, kS_u19, kS_20, kS_u20, kS_21, kS_u21, kS_22, kS_u22, kS_23, kS_u23, kS_24, kS_u24, kS_25, kS_u25, kS_26, kS_u26, aX_0, aX_u0, aX_1, aX_u1, aX_2, aX_u2, aX_3, aX_u3, aX_4, aX_u4, aX_5, aX_u5, aX_6, aX_u6, aX_7, aX_u7, aX_8, aX_u8, aX_9, aX_u9, aX_10, aX_u10, aX_11, aX_u11, ev_eval, ec_eval, emul_eval, eeq_eval, ene_eval, eadd_eval, esub_eval, ediv_eval, emod_eval, elt_eval, eeqz_eval, epos_eval, ele_eval] $[$loc]?)

end

end FullParams

end RegularSampling
