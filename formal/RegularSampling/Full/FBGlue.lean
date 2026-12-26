/-
  The FB and FB′ constants on the machine: the block `fbProg` (`FpFB`), run on a node's reader output, computes
  `c_FB = fbN/fbD` and `c_FB′ = fbNp/fbDp` of the node's residual degree sequence (`cFB_mach`, `cFBp_mach`).
-/
import RegularSampling.Full.QGlue
import RegularSampling.Machine.RM.FpFB
import RegularSampling.Graph.FBSucc
import RegularSampling.Graph.PairUnif

namespace RegularSampling

namespace FullParams

open RM RM.Comp BaseNode Finset Num
open HL (fbM fbM2 fbDl fbSq fbLg fbJ fbL fbBD fbBL fbP fbF fbFD fbFL fbS fbLs fbSp fbN fbD fbNp fbDp)

noncomputable section

variable {n : ℕ} (c : RegNode n) (d : ℕ)

/-- The residual degrees at the positions, as the node reader leaves them. -/
def ysN : ℕ → ℕ := fun p => rdY n d (encE c.E) (encA c.A) (HL.resR (encE c.E) n p)

/-- The number of positions. -/
abbrev mN : ℕ := HL.mOf (encE c.E) n

theorem ysN_pv (p : Fin (mN c)) : ysN c d p = c.resDeg d (pv c p) := by
  unfold ysN; rw [← pv_val, rdY_enc]

theorem image_pv : Finset.univ.image (pv c) = c.residual := by
  ext j
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, rfl⟩; exact ep_mem c _
  · intro hj; exact res_pv c hj

theorem sum_res {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    ∑ j ∈ c.residual, g (c.resDeg d j) = ∑ p ∈ range (mN c), g (ysN c d p) := by
  rw [← image_pv, Finset.sum_image (fun a _ b _ h => pv_inj c h),
    ← Fin.sum_univ_eq_sum_range (fun p => g (ysN c d p))]
  exact sum_congr rfl fun p _ => by rw [ysN_pv]

theorem prod_res {M : Type*} [CommMonoid M] (g : ℕ → M) :
    ∏ j ∈ c.residual, g (c.resDeg d j) = ∏ p ∈ range (mN c), g (ysN c d p) := by
  rw [← image_pv, Finset.prod_image (fun a _ b _ h => pv_inj c h),
    ← Fin.prod_univ_eq_prod_range (fun p => g (ysN c d p))]
  exact prod_congr rfl fun p _ => by rw [ysN_pv]

theorem sup_res : c.residual.sup (c.resDeg d) = (range (mN c)).sup (ysN c d) := by
  rw [← image_pv, Finset.sup_image]
  apply le_antisymm
  · exact Finset.sup_le fun p _ => by
      rw [Function.comp_apply, ← ysN_pv]; exact Finset.le_sup (f := ysN c d) (mem_range.2 p.2)
  · exact Finset.sup_le fun p hp => by
      rw [show ysN c d p = c.resDeg d (pv c ⟨p, mem_range.1 hp⟩) from ysN_pv c d ⟨p, mem_range.1 hp⟩]
      exact Finset.le_sup (f := c.resDeg d ∘ pv c) (mem_univ _)

/-! ### The strata parameters -/

theorem dsM : (resDS d c).M = fbM (mN c) (ysN c d) := by
  rw [DegSeq.M_eq_sum]; exact sum_res c d id

theorem dsM2 : (resDS d c).M2 = fbM2 (mN c) (ysN c d) := sum_res c d fun y => y * (y - 1)

theorem dsDl : (resDS d c).maxDeg = fbDl (mN c) (ysN c d) := sup_res c d

theorem dsSq : (resDS d c).sumSq = fbSq (mN c) (ysN c d) := sum_res c d fun y => (y * (y - 1)) ^ 2

theorem dsLg : (resDS d c).logm = fbLg (mN c) := by
  unfold DegSeq.logm HL.fbLg; rw [show (resDS d c).R.card = c.m from rfl, show mN c = c.m from mOf_enc c]

theorem dsJ : (resDS d c).capJ = fbJ (mN c) (ysN c d) := by
  unfold DegSeq.capJ HL.fbJ; rw [dsM, dsM2, dsLg]

theorem dsL : (resDS d c).capL = fbL (mN c) (ysN c d) := by
  unfold DegSeq.capL HL.fbL; rw [dsM, dsM2, dsLg]

theorem dsBD (i : ℕ) : (resDS d c).bloD i = fbBD (mN c) (ysN c d) i := by
  unfold DegSeq.bloD HL.fbBD; rw [dsM, dsM2, dsDl, dsSq]

theorem dsBL (t j : ℕ) : (resDS d c).bloL t j = fbBL (mN c) (ysN c d) t j := by
  unfold DegSeq.bloL HL.fbBL; rw [dsM, dsM2, dsDl]

theorem dsP : (resDS d c).pairings.card = fbP (mN c) (ysN c d) := by
  unfold HL.fbP
  rw [← dsM]
  by_cases h : Even (resDS d c).M
  · exact DegSeq.card_pairings _ h
  · rw [DegSeq.pairings_eq_empty _ h, Finset.card_empty]
    obtain ⟨k, hk⟩ := Nat.odd_iff.2 (Nat.not_even_iff_odd.1 h |> Nat.odd_iff.1)
    rw [show (resDS d c).M = 2 * ((resDS d c).M / 2) + 1 by omega, HL.npair_odd]

theorem dsF : ∏ j ∈ (resDS d c).R, (((resDS d c).y j).factorial : ℚ) = (fbF (mN c) (ysN c d) : ℚ) := by
  rw [HL.fbF, Nat.cast_prod]
  exact prod_res c d fun y => ((y.factorial : ℕ) : ℚ)

/-! ### `c_FB` and `c_FB′` -/

theorem Tg_zero (w : ℕ → ℚ) (hw : ∀ i, w i = 0) (K : ℕ) : DegSeq.Tg w 0 K = 1 := by
  unfold DegSeq.Tg
  rw [Nat.sub_zero, sum_range_succ']
  simp [prod_range_succ', hw]

theorem prod_frac (b f : ℕ → ℕ) {J t : ℕ} (ht : t ≤ J) (hf : ∀ i < J, 0 < f i) :
    ∏ i ∈ range t, ((b i : ℚ) / f i) =
      (((∏ i ∈ range t, b i) * ∏ s ∈ range (J - t), f (t + s) : ℕ) : ℚ) / ((∏ i ∈ range J, f i : ℕ) : ℚ) := by
  have hsplit : ∏ i ∈ range J, f i = (∏ i ∈ range t, f i) * ∏ s ∈ range (J - t), f (t + s) := by
    rw [← prod_range_add, Nat.add_sub_cancel' ht]
  have h1 : ∏ x ∈ range t, ((f x : ℕ) : ℚ) ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => by exact_mod_cast (hf i (by have := mem_range.1 hi; omega)).ne'
  have h2 : ∏ x ∈ range (J - t), ((f (t + x) : ℕ) : ℚ) ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => by exact_mod_cast (hf (t + i) (by have := mem_range.1 hi; omega)).ne'
  rw [hsplit, prod_div_distrib]
  push_cast
  field_simp

/-- **`c_FB` on the machine.** -/
theorem cFB_mach : (resDS d c).cFB = (fbN (mN c) (ysN c d) : ℚ) / fbD (mN c) (ysN c d) := by
  rw [DegSeq.cFB_closed, dsF, dsP]
  unfold HL.fbN HL.fbD
  by_cases hM : 0 < fbM (mN c) (ysN c d)
  · rw [if_pos hM, if_pos hM]
    have hf : ∀ i < (resDS d c).capJ, 0 < 4 * (i + 1) * (resDS d c).M ^ 2 := fun i _ => by rw [dsM]; positivity
    have hT := DegSeq.Tg_frac (fun i => (resDS d c).bloD i) (fun i => 4 * (i + 1) * (resDS d c).M ^ 2) _ hf
    rw [show DegSeq.Tg (resDS d c).wD 0 (resDS d c).capJ = _ from hT]
    simp only [dsBD, dsM, dsJ]
    rw [HL.fbS]
    simp only [HL.fbFD]
    push_cast
    ring
  · rw [if_neg hM, if_neg hM, Tg_zero _ (fun i => by
      rw [DegSeq.wD, dsM, show fbM (mN c) (ysN c d) = 0 by omega]; simp)]
    ring

/-- **`c_FB′` on the machine.** -/
theorem cFBp_mach : (resDS d c).cFBp = (fbNp (mN c) (ysN c d) : ℚ) / fbDp (mN c) (ysN c d) := by
  rw [DegSeq.cFBp_closed, dsF, dsP]
  unfold HL.fbNp HL.fbDp
  by_cases hM : 0 < fbM (mN c) (ysN c d)
  · rw [if_pos hM, if_pos hM]
    have hfD : ∀ i < (resDS d c).capJ, 0 < 4 * (i + 1) * (resDS d c).M ^ 2 := fun i _ => by rw [dsM]; positivity
    have hfL : ∀ i < (resDS d c).capL, 0 < 2 * (i + 1) * (resDS d c).M ^ 2 := fun i _ => by rw [dsM]; positivity
    have hcol : ∀ t ∈ range ((resDS d c).capJ + 1), (∏ i ∈ range t, (resDS d c).wD i) * DegSeq.Tg ((resDS d c).wL t) 0 (resDS d c).capL =
        ((((∏ i ∈ range t, (resDS d c).bloD i) * ∏ s ∈ range ((resDS d c).capJ - t), (4 * (t + s + 1) * (resDS d c).M ^ 2)) *
          (∑ l ∈ range ((resDS d c).capL + 1), (∏ u ∈ range l, (resDS d c).bloL u t) * ∏ s ∈ range ((resDS d c).capL - l),
            (2 * (l + s + 1) * (resDS d c).M ^ 2)) : ℕ) : ℚ) /
          (((∏ i ∈ range (resDS d c).capJ, 4 * (i + 1) * (resDS d c).M ^ 2) * ∏ u ∈ range (resDS d c).capL, 2 * (u + 1) * (resDS d c).M ^ 2 : ℕ) : ℚ) := by
      intro t ht
      have h1 := prod_frac (fun i => (resDS d c).bloD i) (fun i => 4 * (i + 1) * (resDS d c).M ^ 2)
        (Nat.lt_succ_iff.1 (mem_range.1 ht)) hfD
      have h2 := DegSeq.Tg_frac (fun l => (resDS d c).bloL l t) (fun i => 2 * (i + 1) * (resDS d c).M ^ 2) _ hfL
      rw [show ∏ i ∈ range t, (resDS d c).wD i = _ from h1, show DegSeq.Tg ((resDS d c).wL t) 0 (resDS d c).capL = _ from h2]
      have e1 : ∀ s, 4 * (t + s + 1) * (resDS d c).M ^ 2 = 4 * (t + s + 1) * (resDS d c).M ^ 2 := fun s => rfl
      have hD : ((∏ i ∈ range (resDS d c).capJ, 4 * (i + 1) * (resDS d c).M ^ 2 : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (prod_pos fun i hi => hfD i (mem_range.1 hi)).ne'
      have hL : ((∏ i ∈ range (resDS d c).capL, 2 * (i + 1) * (resDS d c).M ^ 2 : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (prod_pos fun i hi => hfL i (mem_range.1 hi)).ne'
      rw [div_mul_div_comm]
      congr 1
      · push_cast; simp only [add_assoc]
      · push_cast; ring
    rw [sum_congr rfl hcol, ← sum_div]
    simp only [dsBD, dsBL, dsM, dsJ, dsL]
    rw [HL.fbSp]
    simp only [HL.fbLs, HL.fbFD, HL.fbFL]
    push_cast
    simp only [add_assoc]
    ring
  · rw [if_neg hM, if_neg hM]
    have h0 : (resDS d c).M = 0 := by rw [dsM]; omega
    have hw : ∀ i, (resDS d c).wD i = 0 := fun i => by rw [DegSeq.wD, h0]; simp
    have hl : ∀ t i, (resDS d c).wL t i = 0 := fun t i => by rw [DegSeq.wL, h0]; simp
    rw [sum_range_succ']
    simp [hw, Tg_zero _ (hl _)]
    ring

end

end FullParams

end RegularSampling
