/-
  M5, switching samplers: FB's switching loop on the machine. The abstract body is padded with one unit of declared
  work per round (`padBody`), which keeps the law and at most doubles the cost when a round's continuation mass is
  bounded by its cost (`iter_pad_dist`, `iter_pad_cost`); the machine loop over the step program implements the padded
  iteration (`impl_inner`).
-/
import RegularSampling.Full.FBStepFull

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

section Pad

variable {S β : Type}

/-- One unit of declared work before each round. -/
def padBody (b : S → Rand (S ⊕ β)) (s : S) : Rand (S ⊕ β) := Rand.bind (Rand.work 1 0) fun _ => b s

theorem iter_pad_dist (b : S → Rand (S ⊕ β)) (s₀ : S) (y : β) :
    (Rand.iter s₀ (padBody b)).dist y = (Rand.iter s₀ b).dist y := by
  rw [dist_iter, dist_iter]
  have : (fun s x => (padBody b s).dist x) = (fun s x => (b s).dist x) := by
    funext s x; unfold padBody; rw [dist_bind_work]
  rw [this]

theorem padBody_cost (b : S → Rand (S ⊕ β)) (e : ℕ) (s : S) : (padBody b s).cost e = 1 + (b s).cost e := by
  unfold padBody; rw [Rand.cost_bind_work]; simp

theorem iter_pad_cost (b : S → Rand (S ⊕ β)) (e : ℕ) (hmass : ∀ s, ∑' s', (b s).dist (.inl s') ≤ (b s).cost e)
    (s₀ : S) : (Rand.iter s₀ (padBody b)).cost e ≤ 2 * (Rand.iter s₀ b).cost e + 1 := by
  rw [cost_iter, cost_iter]
  have hD : (fun s x => (padBody b s).dist x) = (fun s x => (b s).dist x) := by
    funext s x; unfold padBody; rw [dist_bind_work]
  have hK : (fun s => (padBody b s).cost e) = (fun s => 1 + (b s).cost e) := funext (padBody_cost b e)
  rw [hD, hK]
  set Dk : S → S ⊕ β → ℝ≥0∞ := fun s x => (b s).dist x
  set Kb : S → ℝ≥0∞ := fun s => (b s).cost e
  change ⨆ N, iterCostAux Dk (fun s => 1 + Kb s) N s₀ ≤ 2 * iterCostLim Dk Kb s₀ + 1
  refine iterCost_le_of_super Dk _ (fun s => 2 * iterCostLim Dk Kb s + 1) (fun s => ?_) s₀
  unfold costOp
  have hfix := iterCostLim_fix Dk Kb s
  unfold costOp at hfix
  have hsplit : ∑' x, Dk s x * Sum.elim (fun s => 2 * iterCostLim Dk Kb s + 1) (fun _ => 0) x =
      2 * ∑' x, Dk s x * Sum.elim (iterCostLim Dk Kb) (fun _ => 0) x + ∑' s', Dk s (.inl s') := by
    have h1 : ∑' s', Dk s (.inl s') = ∑' x, Dk s x * Sum.elim (fun _ => (1 : ℝ≥0∞)) (fun _ => 0) x := by
      rw [tsum_sum_type]; simp
    rw [h1, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    refine tsum_congr fun x => ?_
    rcases x with s' | a
    · simp only [Sum.elim_inl]; ring
    · simp
  rw [hsplit]
  have hm := hmass s
  calc 1 + Kb s + (2 * ∑' x, Dk s x * Sum.elim (iterCostLim Dk Kb) (fun _ => 0) x + ∑' s', Dk s (.inl s'))
      ≤ 1 + Kb s + (2 * ∑' x, Dk s x * Sum.elim (iterCostLim Dk Kb) (fun _ => 0) x + Kb s) := by gcongr
    _ = 2 * (Kb s + ∑' x, Dk s x * Sum.elim (iterCostLim Dk Kb) (fun _ => 0) x) + 1 := by ring
    _ = 2 * iterCostLim Dk Kb s + 1 := by rw [← hfix]

end Pad

section Inv

variable {n : ℕ} (D : DegSeq n)

/-- The loop's invariant: a pairing in an allowed stratum. -/
def fbInv (π : D.Pairing) : Prop := π ∈ D.pairings ∧ ∃ J, J ≤ D.capJ ∧ D.fbSystem.stratum π = some J

theorem bernoulli_zero_true : (Rand.bernoulli 0).dist true = 0 := by
  rw [Rand.bernoulli_dist 0 le_rfl zero_le_one]; simp

open Classical in
/-- **The invariant is preserved.** -/
theorem fbInv_pres (π π' : D.Pairing) (hI : fbInv D π) (h : (D.fbSystem.body π).dist (.inl π') ≠ 0) : fbInv D π' := by
  obtain ⟨hπ, J, hJ, hst⟩ := hI
  have h' : D.fbSystem.D π (.inl π') ≠ 0 := h
  rw [SwitchSystem.D_inl] at h'
  split_ifs at h' with hc
  · obtain ⟨hf, hs⟩ := hc
    obtain ⟨hab, hcp⟩ := mul_ne_zero_iff.1 h'
    have hfilt := Nat.cast_ne_zero.1 (mul_ne_zero_iff.1 hab).2
    obtain ⟨z, hz⟩ := Finset.card_ne_zero.1 hfilt
    simp only [Finset.mem_filter] at hz
    obtain ⟨hzs, hmv⟩ := hz
    have hzs' : z ∈ D.dslots π := hzs
    change D.dmove π z = some π' at hmv
    unfold DegSeq.dmove at hmv
    split_ifs at hmv with hval
    have hπ'eq : π' = D.repair π (dList D π z) := (Option.some.inj hmv).symm
    have hnd := nodup_of_valid D hπ hzs' hval
    refine ⟨hπ'eq ▸ repair_dList_mem D hπ hnd, ?_⟩
    -- a positive continuation probability needs a positive `b̲`
    have hblo : D.fbSystem.blo (D.fbSystem.stratum π) (D.fbSystem.stratum π') ≠ 0 := by
      intro h0; apply hcp; unfold SwitchSystem.contProb; rw [h0]; simpa using bernoulli_zero_true
    rw [hst] at hblo
    rcases hs' : D.fbSystem.stratum π' with _ | j'
    · rw [hs'] at hblo; exact absurd rfl hblo
    · rw [hs'] at hblo
      have : j' + 1 = J := by
        by_contra hj
        apply hblo
        show (if j' + 1 = J then D.bloD j' else 0) = 0
        rw [if_neg hj]
      exact ⟨j', by omega, rfl⟩
  · exact absurd rfl h'

/-- Reading back a pairing from its state. -/
def dStE (σ : Fin NU → ℕ) : D.Pairing := if h : ∃ π, stE D π = σ then h.choose else id

theorem stE_inj {π π' : D.Pairing} (h : stE D π = stE D π') : π = π' := by
  have := congrArg (fun σ => σ (L 2)) h
  simp only [stE, uS_L, tS_2] at this
  exact arr_pext_inj D this

theorem dStE_stE (π : D.Pairing) : dStE D (stE D π) = π := by
  unfold dStE
  have h : ∃ π', stE D π' = stE D π := ⟨π, rfl⟩
  rw [dif_pos h]
  exact stE_inj D h.choose_spec

/-- Reading back an exit. -/
def dStOut (σ : Fin NU → ℕ) : Option D.Pairing := if h : ∃ o, stOut D o = σ then h.choose else none

theorem stOut_inj {o o' : Option D.Pairing} (h : stOut D o = stOut D o') : o = o' := by
  have hfl := congrArg (fun σ => σ (X 21)) h
  rcases o with _ | π <;> rcases o' with _ | π' <;> simp only [stOut, uS_X, xS_21] at hfl
  · rfl
  · exact absurd hfl (by decide)
  · exact absurd hfl (by decide)
  · have := congrArg (fun σ => σ (L 2)) h
    simp only [stOut, uS_L, tS_2] at this
    rw [arr_pext_inj D this]

theorem dStOut_stOut (o : Option D.Pairing) : dStOut D (stOut D o) = o := by
  unfold dStOut
  have h : ∃ o', stOut D o' = stOut D o := ⟨o, rfl⟩
  rw [dif_pos h]
  exact stOut_inj D h.choose_spec

theorem msz_stOut (o : Option D.Pairing) : msz (stOut D o) ≤ Nat.size (VU D.M n) := by
  obtain ⟨hm2, hm2sq, hdl, hsq⟩ := stepBounds D
  have hm : D.M + n + 8 ≤ VU D.M n := le_VU le_rfl
  have hm4 : D.M ^ 4 ≤ VU D.M n := (Nat.pow_le_pow_left (by omega) 4).trans (poly_le_VU D.M n (by norm_num))
  have how' := (VT_le_VU D.M n).trans' (OWD_le D)
  rcases o with _ | π
  · unfold stOut; utac
  · have hg1 : ∀ s < D.M, D.pext π s < D.M + 1 := fun s hs => by have := pext_lt' D π s hs; omega
    have hPV := arr_le_VU (nv := n) hg1
    unfold stOut; utac

end Inv

section Loop

variable {n : ℕ} (D : DegSeq n)

open Classical in
/-- A round's continuation mass is paid by its cost. -/
theorem fb_mass (e : ℕ) (π : D.Pairing) :
    ∑' s', (D.fbSystem.body π).dist (.inl s') ≤ (D.fbSystem.body π).cost e := by
  have hm : ∑' s', (D.fbSystem.body π).dist (.inl s') ≤ 1 :=
    (ENNReal.tsum_comp_le_tsum_of_injective Sum.inl_injective _).trans (Rand.mass_le_one _)
  rcases le_or_gt 1 ((D.fbSystem.body π).cost e) with hc | hc
  · exact hm.trans hc
  · have h0 : ∀ s', (D.fbSystem.body π).dist (.inl s') = 0 := by
      intro s'
      unfold SwitchSystem.body at hc ⊢
      split_ifs at hc ⊢ with h1 h2
      · exact dist_pure_ne (by simp)
      · exfalso
        rw [Rand.cost_bind_work] at hc
        have : (1 : ℝ≥0∞) ≤ ((D.fbSystem.stepWork * (D.fbSystem.stepSize + 1) ^ e : ℕ) : ℝ≥0∞) := by
          have h1 : 1 ≤ D.fbSystem.stepWork := by
            show 1 ≤ D.switchWork
            unfold DegSeq.switchWork; exact Nat.one_le_pow _ _ (by omega)
          exact_mod_cast Nat.mul_le_mul h1 (Nat.one_le_pow _ _ (by omega))
        exact absurd (this.trans le_self_add) (not_le.2 hc)
      · exact dist_pure_ne (by simp)
    simp [h0]

theorem ev_X_mc (j : Fin 44) : (ev (X j) : RM.LE NU).mc ≤ 5 := by
  simp [ev, RM.LE.mc]

/-- The cost bound of the inner loop. -/
def Kloop (k b₀ M n e : ℕ) : ℕ := Kstep k b₀ M n e + Kcond k b₀ (ev (X 4) : RM.LE NU) (Nat.size (VU M n))

theorem condX4_le (k b₀ : ℕ) {σ : Fin NU → ℕ} (h : msz σ ≤ Nat.size (VU D.M n)) :
    condC k b₀ (ev (X 4)) σ + 2 * opc k (bitsE b₀ (ev (X 4)) σ) ≤ Kcond k b₀ (ev (X 4) : RM.LE NU) (Nat.size (VU D.M n)) :=
  cond_cost_le k b₀ _ (ev_X_mc 4) h

/-- **The inner loop implements the padded switching iteration.** -/
theorem impl_inner_pad (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (π₀ : D.Pairing) (hI : fbInv D π₀) :
    Impl ((RS.loop (ev (X 4)) stepRS).den k b₀ (stE D π₀)) (Rand.iter π₀ (padBody D.fbSystem.body)) (stOut D)
      (2 * ((Kloop k b₀ D.M n e : ℝ≥0∞) + Kloop k b₀ D.M n e + Kloop k b₀ D.M n e) + Kloop k b₀ D.M n e) e := by
  set KL := Kloop k b₀ D.M n e
  have hKc : Kcond k b₀ (ev (X 4) : RM.LE NU) (Nat.size (VU D.M n)) ≤ KL := Nat.le_add_left _ _
  have hcE : ∀ π, (ev (X 4) : RM.LE NU).eval (stE D π) ≠ 0 := fun π => by
    simp [ev, RM.LE.eval, stE, uS_X, xS_4]
  have hcOut : ∀ o, (ev (X 4) : RM.LE NU).eval (stOut D o) = 0 := fun o => by
    rcases o with _ | π <;> simp [ev, RM.LE.eval, stOut, uS_X, xS_4]
  have hF : ∀ x : D.Pairing ⊕ Option D.Pairing, msz (Sum.elim (stE D) (stOut D) x) ≤ Nat.size (VU D.M n) := by
    rintro (π | o)
    · exact msz_stE D π
    · exact msz_stOut D o
  have hiter := RS.impl_loop_inv (e := e) k b₀ (ev (X 4)) stepRS (padBody D.fbSystem.body) (fbInv D)
    (fun s s' hs h => fbInv_pres D s s' hs (by
      intro h0; apply h; unfold padBody; rw [dist_bind_work]; exact h0))
    (stE D) (stOut D) (dStE D) (fun s _ => dStE_stE D s) (dStOut D) (dStOut_stOut D) hcE hcOut
    (KL : ℝ≥0∞) (KL : ℝ≥0∞) (KL : ℝ≥0∞)
    (fun s hs => by
      obtain ⟨hπ, J, hJ, hst⟩ := hs
      have h1 := Impl.work_right (impl_step D s k b₀ he hπ hst hJ) 1 0
      have h2 := Impl.cond_tail h1 (condC k b₀ (ev (X 4))) (K₀ := (Kcond k b₀ (ev (X 4) : RM.LE NU)
        (Nat.size (VU D.M n)) : ℝ≥0∞)) (fun x => by
          have := condX4_le D k b₀ (hF x)
          exact_mod_cast (Nat.le_add_right _ _).trans this)
      have h3 : ((Kstep k b₀ D.M n e : ℝ≥0∞) + (Kcond k b₀ (ev (X 4) : RM.LE NU) (Nat.size (VU D.M n)) : ℝ≥0∞))
          = (KL : ℝ≥0∞) := by simp only [KL, Kloop]; push_cast; rfl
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
theorem impl_inner (k b₀ : ℕ) {e : ℕ} (he : 54 ≤ e) (π₀ : D.Pairing) (hI : fbInv D π₀) :
    Impl ((RS.loop (ev (X 4)) stepRS).den k b₀ (stE D π₀)) (Rand.iter π₀ D.fbSystem.body) (stOut D)
      ((2 * ((Kloop k b₀ D.M n e : ℝ≥0∞) + Kloop k b₀ D.M n e + Kloop k b₀ D.M n e) + Kloop k b₀ D.M n e) * (2 + 1)) e :=
  Impl.trans_law (impl_inner_pad D k b₀ he π₀ hI) (iter_pad_dist _ π₀) (by
    refine (iter_pad_cost _ e (fb_mass D e) π₀).trans ?_
    rw [mul_add, mul_one]
    gcongr
    norm_num)

end Loop

end

end FullParams

end RegularSampling
