/-
  M5, switching samplers (FB′): FB′'s switching loop on the machine, as for FB (`FBLoop`): the machine loop over FB′'s
  step program implements the padded iteration, hence FB′'s switching iteration (`impl_innerP`).
-/
import RegularSampling.Full.FBpStep
import RegularSampling.Full.FBLoop

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

section Loop

variable {n : ℕ} (D : DegSeq n)

/-- The loop's invariant: a pairing in an allowed stratum. -/
def fbpInv (π : D.Pairing) : Prop := π ∈ D.pairings ∧ D.fbpSystem.stratum π ∈ D.fbpSystem.strata

open Classical in
/-- **The invariant is preserved.** -/
theorem fbpInv_pres (π π' : D.Pairing) (hI : fbpInv D π) (h : (D.fbpSystem.body π).dist (.inl π') ≠ 0) :
    fbpInv D π' := by
  obtain ⟨hπ, hstr⟩ := hI
  have h' : D.fbpSystem.D π (.inl π') ≠ 0 := h
  rw [SwitchSystem.D_inl] at h'
  split_ifs at h' with hc
  · obtain ⟨hf, -⟩ := hc
    obtain ⟨hab, -⟩ := mul_ne_zero_iff.1 h'
    have hfilt := Nat.cast_ne_zero.1 (mul_ne_zero_iff.1 hab).2
    obtain ⟨z, hz⟩ := Finset.card_ne_zero.1 hfilt
    simp only [Finset.mem_filter] at hz
    obtain ⟨hzs, hmv⟩ := hz
    obtain ⟨h1, h2, -⟩ := D.fbp_move π hπ hstr hf z hzs π' hmv
    exact ⟨h1, h2⟩
  · exact absurd rfl h'

open Classical in
/-- A round's continuation mass is paid by its cost. -/
theorem fbp_mass (e : ℕ) (π : D.Pairing) :
    ∑' s', (D.fbpSystem.body π).dist (.inl s') ≤ (D.fbpSystem.body π).cost e := by
  have hm : ∑' s', (D.fbpSystem.body π).dist (.inl s') ≤ 1 :=
    (ENNReal.tsum_comp_le_tsum_of_injective Sum.inl_injective _).trans (Rand.mass_le_one _)
  rcases le_or_gt 1 ((D.fbpSystem.body π).cost e) with hc | hc
  · exact hm.trans hc
  · have h0 : ∀ s', (D.fbpSystem.body π).dist (.inl s') = 0 := by
      intro s'
      unfold SwitchSystem.body at hc ⊢
      split_ifs at hc ⊢ with h1 h2
      · exact dist_pure_ne (by simp)
      · exfalso
        rw [Rand.cost_bind_work] at hc
        have : (1 : ℝ≥0∞) ≤ ((D.fbpSystem.stepWork * (D.fbpSystem.stepSize + 1) ^ e : ℕ) : ℝ≥0∞) := by
          have h1 : 1 ≤ D.fbpSystem.stepWork := by
            show 1 ≤ D.switchWork
            unfold DegSeq.switchWork; exact Nat.one_le_pow _ _ (by omega)
          exact_mod_cast Nat.mul_le_mul h1 (Nat.one_le_pow _ _ (by omega))
        exact absurd (this.trans le_self_add) (not_le.2 hc)
      · exact dist_pure_ne (by simp)
    simp [h0]

/-- The cost bound of the inner loop. -/
def KloopP (k b₀ M n e : ℕ) : ℕ := KstepP k b₀ M n e + Kcond k b₀ (ev (X 4) : RM.LE NU) (Nat.size (VU M n))

/-- **The inner loop implements the padded switching iteration.** -/
theorem impl_innerP_pad (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (π₀ : D.Pairing) (hI : fbpInv D π₀) :
    Impl ((RS.loop (ev (X 4)) stepPRS).den k b₀ (stE D π₀)) (Rand.iter π₀ (padBody D.fbpSystem.body)) (stOut D)
      (2 * ((KloopP k b₀ D.M n e : ℝ≥0∞) + KloopP k b₀ D.M n e + KloopP k b₀ D.M n e) + KloopP k b₀ D.M n e) e := by
  set KL := KloopP k b₀ D.M n e
  have hKc : Kcond k b₀ (ev (X 4) : RM.LE NU) (Nat.size (VU D.M n)) ≤ KL := Nat.le_add_left _ _
  have hcE : ∀ π, (ev (X 4) : RM.LE NU).eval (stE D π) ≠ 0 := fun π => by
    simp [ev, RM.LE.eval, stE, uS_X, xS_4]
  have hcOut : ∀ o, (ev (X 4) : RM.LE NU).eval (stOut D o) = 0 := fun o => by
    rcases o with _ | π <;> simp [ev, RM.LE.eval, stOut, uS_X, xS_4]
  have hF : ∀ x : D.Pairing ⊕ Option D.Pairing, msz (Sum.elim (stE D) (stOut D) x) ≤ Nat.size (VU D.M n) := by
    rintro (π | o)
    · exact msz_stE D π
    · exact msz_stOut D o
  have hiter := RS.impl_loop_inv (e := e) k b₀ (ev (X 4)) stepPRS (padBody D.fbpSystem.body) (fbpInv D)
    (fun s s' hs h => fbpInv_pres D s s' hs (by
      intro h0; apply h; unfold padBody; rw [dist_bind_work]; exact h0))
    (stE D) (stOut D) (dStE D) (fun s _ => dStE_stE D s) (dStOut D) (dStOut_stOut D) hcE hcOut
    (KL : ℝ≥0∞) (KL : ℝ≥0∞) (KL : ℝ≥0∞)
    (fun s hs => by
      obtain ⟨hπ, hstr⟩ := hs
      obtain ⟨⟨l, j⟩, hmem, hst⟩ := Finset.mem_image.1 hstr
      obtain ⟨hl, hj⟩ := Finset.mem_product.1 hmem
      have h1 := Impl.work_right (impl_stepP D k b₀ he hπ hst.symm (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))) 1 0
      have h2 := Impl.cond_tail h1 (condC k b₀ (ev (X 4))) (K₀ := (Kcond k b₀ (ev (X 4) : RM.LE NU)
        (Nat.size (VU D.M n)) : ℝ≥0∞)) (fun x => by
          have := condX4_le D k b₀ (hF x)
          exact_mod_cast (Nat.le_add_right _ _).trans this)
      have h3 : ((KstepP k b₀ D.M n e : ℝ≥0∞) + (Kcond k b₀ (ev (X 4) : RM.LE NU) (Nat.size (VU D.M n)) : ℝ≥0∞))
          = (KL : ℝ≥0∞) := by simp only [KL, KloopP]; push_cast; rfl
      rw [h3] at h2
      exact h2)
    (fun s _ => by
      have := condX4_le D k b₀ (msz_stE D s)
      have h' : ((2 * opc k (bitsE b₀ (ev (X 4)) (stE D s)) : ℕ) : ℝ≥0∞) ≤ (KL : ℝ≥0∞) := by
        exact_mod_cast ((Nat.le_add_left _ _).trans this).trans hKc
      calc (2 * opc k (bitsE b₀ (ev (X 4)) (stE D s)) : ℝ≥0∞)
          = ((2 * opc k (bitsE b₀ (ev (X 4)) (stE D s)) : ℕ) : ℝ≥0∞) := by push_cast; ring
        _ ≤ (KL : ℝ≥0∞) * 1 := by rw [mul_one]; exact h'
        _ ≤ _ := by gcongr; exact le_add_self)
    (fun o => by
      have := condX4_le D k b₀ (msz_stOut D o)
      have h' : ((2 * opc k (bitsE b₀ (ev (X 4)) (stOut D o)) : ℕ) : ℝ≥0∞) ≤ (KL : ℝ≥0∞) := by
        exact_mod_cast ((Nat.le_add_left _ _).trans this).trans hKc
      calc (2 * opc k (bitsE b₀ (ev (X 4)) (stOut D o)) : ℝ≥0∞)
          = ((2 * opc k (bitsE b₀ (ev (X 4)) (stOut D o)) : ℕ) : ℝ≥0∞) := by push_cast; ring
        _ ≤ _ := h')
    (fun s _ => by rw [padBody_cost]; exact le_self_add) π₀ hI
  have hw : (condC k b₀ (ev (X 4)) (stE D π₀) : ℝ≥0∞) ≤ (KL : ℝ≥0∞) := by
    have := condX4_le D k b₀ (msz_stE D π₀)
    exact_mod_cast ((Nat.le_add_right _ _).trans this).trans hKc
  exact Impl.work_left (condC k b₀ (ev (X 4)) (stE D π₀)) hiter hw

/-- **The inner loop implements FB's switching iteration.** -/
theorem impl_innerP (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (π₀ : D.Pairing) (hI : fbpInv D π₀) :
    Impl ((RS.loop (ev (X 4)) stepPRS).den k b₀ (stE D π₀)) (Rand.iter π₀ D.fbpSystem.body) (stOut D)
      ((2 * ((KloopP k b₀ D.M n e : ℝ≥0∞) + KloopP k b₀ D.M n e + KloopP k b₀ D.M n e) + KloopP k b₀ D.M n e) * (2 + 1)) e :=
  Impl.trans_law (impl_innerP_pad D k b₀ he π₀ hI) (iter_pad_dist _ π₀) (by
    refine (iter_pad_cost _ e (fbp_mass D e) π₀).trans ?_
    rw [mul_add, mul_one]
    gcongr
    norm_num)

end Loop

end

end FullParams

end RegularSampling
