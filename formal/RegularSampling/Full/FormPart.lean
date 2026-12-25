/-
  The formula part (M5, formula nodes): `setup ; SAR-BF step ; output`.

  * `attemptBody_form`: at a formula node the attempt step is the SAR-BF step mapped through the exposure, after
    the declared work;
  * `Impl.of_step`: an implementation of the SAR-BF step's law (with the output read through the exposure) is one of
    the attempt step.
-/
import RegularSampling.Full.PropCost
import RegularSampling.Full.RSNode

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

variable (Θ : FullParams)

/-- **An implementation of the step gives one of the attempt step.** -/
theorem Impl.of_step {α β δ γ : Type} {e : ℕ} {P : Rand α} {sb : Rand β} {φ : β → δ} {pk : δ → γ} {G : γ → α}
    {K : ℝ≥0∞} (w : ℕ) (h : Impl P sb (fun b => G (pk (φ b))) K e) :
    Impl P (Rand.bind (Rand.bind (Rand.work w w) fun _ => Rand.map φ sb) fun o => Rand.pure (pk o)) G K e := by
  refine ⟨fun F => ?_, h.2.trans ?_⟩
  · rw [h.1 F, tsum_bind]
    simp_rw [tsum_rpure]
    rw [tsum_work, tsum_rmap]
  · gcongr
    rw [cost_bind, cost_bind, tsum_unit, dist_work, one_mul, cost_map]
    simp only [cost_pure, mul_zero, tsum_zero, add_zero]
    exact le_add_self

/-- **An implementation of the SAR-BF step at a formula node implements the attempt step**, with the output read
through the exposure. -/
theorem Impl.attempt_form {n d : ℕ} {v : RegNode n} (hf : (Θ.nodeType d v).isFormula = true)
    (h : v.residual.Nonempty) {α : Type} {e : ℕ} {P : Rand α} {G : RegNode n ⊕ Option (Fin n → Fin n → Bool) → α}
    {K : ℝ≥0∞} {Fs : Option (Finset (Fin n)) → α}
    (himpl : Impl P (sarbfStep (proposal d v (RegNode.exposed (Θ.rule d) v h))
      (Θ.coinFor d v (RegNode.exposed (Θ.rule d) v h)) (Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h)) (slack v))
      Fs K e)
    (hnone : Fs none = G (Sum.inr none))
    (hsome : ∀ S, Fs (some S) = G (Sum.inl (v.expose (RegNode.exposed (Θ.rule d) v h) S))) :
    Impl P (attemptBody (Θ.programs n d) v) G K e := by
  have ht : (Θ.programs n d).isTerminal v = false := by simp [programs, hf]
  unfold attemptBody
  rw [if_neg (by simp [ht])]
  show Impl P (Rand.bind (Θ.stepProg d v) _) G K e
  unfold stepProg
  rw [dif_pos h]
  refine Impl.of_step _ (Impl.congr_F himpl fun o => ?_)
  cases o with
  | none => exact hnone
  | some S => exact hsome S


/-! ### The proposal on the step region -/

/-- The step region: the proposal's registers, the coin output, the acceptance flag, and `X` scratch registers. -/
abbrev ABr (X : ℕ) : ℕ := 71 + (2 + X)

def riF (X : ℕ) : Fin (ABr X) := Fin.castAdd (2 + X) (PR 7)
def oF (X : ℕ) : Fin (ABr X) := Fin.natAdd 71 (Fin.castAdd X 0)
def rfF (X : ℕ) : Fin (ABr X) := Fin.natAdd 71 (Fin.castAdd X 1)

/-- The proposal machine on the step region. -/
def qRS (c₀ X : ℕ) : RS (ABr X) := (propRS c₀).rename (Fin.castAdd (2 + X))

theorem merge_castAdd_append {a b : ℕ} (P P' : Fin a → ℕ) (z : Fin b → ℕ) :
    merge (Fin.castAdd b) (Fin.append P z) P' = Fin.append P' z :=
  merge_eq_of (Fin.castAdd_injective a b) _ _ _ (fun i => by simp) (fun j hj => by
    refine Fin.addCases (motive := fun j => (∀ i, Fin.castAdd b i ≠ j) → Fin.append P' z j = Fin.append P z j)
      (fun i hi => absurd rfl (hi i)) (fun i _ => by simp) j hj)

/-- **The proposal on the step region**, from any flag registers in `{0, 1}`. -/
theorem qRS_impl {n d : ℕ} (v : RegNode n) (u : Fin n) (hn : 1 ≤ n) (hd : d ≤ n) {Cc : ℝ}
    (ht : IM.Tame Cc (resSeq d v)) (hm : 3 ≤ v.m) {c₀ : ℕ} (hC : Cc + 2 ≤ c₀) {kk e : ℕ}
    (he : 224 ≤ e) (hne : (v.cands d u).Nonempty) (hk : v.resDeg d u ≤ (v.cands d u).card) {X : ℕ}
    (z : Fin (2 + X) → ℕ) (hz : ∀ i, z i ≤ 1) (b : ℕ) :
    Impl ((qRS c₀ X).den kk b (Fin.append (Pin n d (encE v.E) (encA v.A) u) z)) (proposal d v u)
      (fun S => Fin.append (Pout n d (encE v.E) (encA v.A) u S) z)
      ((KPqN kk c₀ e n * 2 ^ 53 : ℕ) * (((b + 1) ^ 53 : ℕ) : ℝ≥0∞)) e := by
  set τ := Fin.append (Pin n d (encE v.E) (encA v.A) u) z with hτ
  have hcomp : τ ∘ Fin.castAdd (2 + X) = Pin n d (encE v.E) (encA v.A) u := by
    funext i; simp [hτ]
  have hout : mszOut (Fin.castAdd (2 + X)) τ ≤ 1 :=
    (mszOut_castAdd_le _ _).trans (RM.msz_le_of _ 1 fun i => (Nat.size_le_size (hz i)).trans (by simp))
  have h0 := propRS_impl v u hn hd ht hm hC (kk := kk) (b₀ := max b (mszOut (Fin.castAdd (2 + X)) τ)) he hne hk
  rw [← hcomp] at h0
  have h1 := Impl.rename (Fin.castAdd_injective _ _) kk b (propRS c₀) τ h0
  refine (Impl.congr_F h1 fun S => merge_castAdd_append _ _ _).mono ?_
  refine (Kprop_le kk _ c₀ n e).trans ?_
  have hb : max b (mszOut (Fin.castAdd (2 + X)) τ) + 1 ≤ 2 * (b + 1) := by omega
  have hp : (max b (mszOut (Fin.castAdd (2 + X)) τ) + 1) ^ 53 ≤ 2 ^ 53 * (b + 1) ^ 53 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left hb 53
  rw [← Nat.cast_mul]
  exact_mod_cast (Nat.mul_le_mul_left _ hp).trans (le_of_eq (by ring))

theorem proposal_cost_ge {n d : ℕ} (v : RegNode n) (u : Fin n) (e : ℕ) : 1 ≤ (proposal d v u).cost e := by
  unfold proposal
  rw [cost_bind]
  refine le_trans ?_ le_self_add
  refine le_trans ?_ (bernoulli_cost_ge _ e)
  exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)

/-! ### The formula part on its register file -/

/-- The SAR-BF region: Huber's registers, then the step region. -/
abbrev NY (X : ℕ) : ℕ := 22 + RM.Comp.PR + ABr X

/-- The formula part's registers: the node's `14` top registers and the type register, then the SAR-BF region. -/
abbrev NF (X : ℕ) : ℕ := 15 + NY X

/-- **The formula part**: setup, the SAR-BF step on its region, output. -/
def FR (c₀ X : ℕ) (cRS : RS (ABr X)) (fSet fOut : LS (NF X)) : RS (NF X) :=
  .seq (.det fSet) (.seq ((sarbfRS (qRS c₀ X) cRS (riF X) (oF X) (rfF X)).rename (Fin.natAdd 15)) (.det fOut))

theorem riF_ne_oF (X : ℕ) : riF X ≠ oF X := fun h => by
  have := congrArg Fin.val h; simp [riF, oF] at this
theorem riF_ne_rfF (X : ℕ) : riF X ≠ rfF X := fun h => by
  have := congrArg Fin.val h; simp [riF, rfF] at this
theorem oF_ne_rfF (X : ℕ) : oF X ≠ rfF X := fun h => by
  have := congrArg Fin.val h; simp [oF, rfF] at this

theorem Pin_upd {n : ℕ} (d E A u : ℕ) (S : Finset (Fin n)) :
    Function.update (Pin n d E A u) (PR 7) (encE S) = Pout n d E A u S := by
  unfold Pin Pout; exact update_append_natAdd _ _ _ _

theorem upd_riF {n : ℕ} (d E A u : ℕ) (S : Finset (Fin n)) {X : ℕ} (z : Fin (2 + X) → ℕ) :
    Function.update (Fin.append (Pin n d E A u) z) (riF X) (encE S) = Fin.append (Pout n d E A u S) z := by
  unfold riF; rw [update_append_castAdd, Pin_upd]

theorem upd_rfF (P : Fin 71 → ℕ) {X : ℕ} (x : ℕ) :
    Function.update (Fin.append P (0 : Fin (2 + X) → ℕ)) (rfF X) x =
      Fin.append P (Function.update 0 (Fin.castAdd X 1) x) := by
  unfold rfF; exact update_append_natAdd _ _ _ _

theorem upd_oF (P : Fin 71 → ℕ) {X : ℕ} (z : Fin (2 + X) → ℕ) (x : ℕ) :
    Function.update (Fin.append P z) (oF X) x = Fin.append P (Function.update z (Fin.castAdd X 0) x) := by
  unfold oF; exact update_append_natAdd _ _ _ _

/-- **The formula part implements the SAR-BF step**, given the setup run (to Huber's input with `B̃`, `ε` and the
proposal's input), the output runs, and the coin machine (from the base region and from the acceptance stage's). -/
theorem formPart_impl {n d : ℕ} (v : RegNode n) (u : Fin n) (hn : 1 ≤ n) (hd : d ≤ n) {Cc : ℝ}
    (ht : IM.Tame Cc (resSeq d v)) (hm : 3 ≤ v.m) {c₀ : ℕ} (hC : Cc + 2 ≤ c₀) {k e₁ e : ℕ}
    (he₁ : 224 ≤ e₁) (hne : (v.cands d u).Nonempty) (hk : v.resDeg d u ≤ (v.cands d u).card)
    {X : ℕ} (cRS : RS (ABr X)) (fSet fOut : LS (NF X)) (H₀ H₁ : Fin 15 → ℕ)
    {Fs : Option (Finset (Fin n)) → Fin (NF X) → ℕ} {S₁ W₁ C₁ S₂ W₂ C₂ : ℕ} (Bt ε : ℚ)
    (hset : LS.Run fSet (Fin.append H₀ 0) (Fin.append H₁ (hIn (Fin.append (Pin n d (encE v.E) (encA v.A) u) 0)
      Bt.num.toNat Bt.den ε.num.toNat ε.den)) S₁ W₁)
    (hc₁ : fSet.mc ≤ C₁) (hW₁ : msz (Fin.append H₀ (0 : Fin (NY X) → ℕ)) ≤ W₁)
    (hout : ∀ o : Option (Finset (Fin n)), LS.Run fOut (Fin.append H₁ (sbOut (Fin.append (Pin n d (encE v.E)
      (encA v.A) u) 0) (riF X) (encE (n := n)) o)) (Fs o) S₂ W₂)
    (hW₂ : ∀ o : Option (Finset (Fin n)), msz (Fin.append H₁ (sbOut (Fin.append (Pin n d (encE v.E) (encA v.A) u) 0)
      (riF X) (encE (n := n)) o)) ≤ W₂)
    (hc₂ : fOut.mc ≤ C₂) (Kc : ℝ≥0∞) (cc : ℕ)
    (hc : ∀ b S, (proposal d v u).dist S ≠ 0 →
      Impl (cRS.den k b (Fin.append (Pout n d (encE v.E) (encA v.A) u S) 0)) (Θ.coinFor d v u S)
        (fun B => Fin.append (Pout n d (encE v.E) (encA v.A) u S) (Function.update 0 (Fin.castAdd X 0) B.toNat))
        (Kc * (((b + 1) ^ cc : ℕ) : ℝ≥0∞)) e₁)
    (KcA : ℝ≥0∞) (ccA : ℕ)
    (hcA : ∀ b S, (proposal d v u).dist S ≠ 0 →
      Impl (cRS.den k b (Fin.append (Pout n d (encE v.E) (encA v.A) u S) (Function.update 0 (Fin.castAdd X 1) 1)))
        (Θ.coinFor d v u S)
        (fun B => Fin.append (Pout n d (encE v.E) (encA v.A) u S)
          (Function.update (Function.update 0 (Fin.castAdd X 1) 1) (Fin.castAdd X 0) B.toNat))
        (KcA * (((b + 1) ^ ccA : ℕ) : ℝ≥0∞)) e)
    (hBt : 2 ≤ Bt) (hε : 0 < ε) (hε1 : ε ≤ 161 / 250) (he : max 53 cc + e₁ ≤ e) (he' : 160 ≤ e) :
    Impl ((FR c₀ X cRS fSet fOut).den k 0 (Fin.append H₀ 0))
      (sarbfStep (proposal d v u) (Θ.coinFor d v u) Bt ε) Fs
      (KSb ((KPqN k c₀ e₁ n * 2 ^ 53 : ℕ) : ℝ≥0∞) Kc ((KPqN k c₀ e n * 2 ^ 53 : ℕ) : ℝ≥0∞) KcA 53 cc 53 ccA k
          (max 0 (mszOut (Fin.natAdd 15) (Fin.append H₁ (hIn (Fin.append (Pin n d (encE v.E) (encA v.A) u)
            (0 : Fin (2 + X) → ℕ)) Bt.num.toNat Bt.den ε.num.toNat ε.den))))
          (msz (Fin.append (Pin n d (encE v.E) (encA v.A) u) (0 : Fin (2 + X) → ℕ))) (n * n + 1) +
        (detK k 0 S₂ W₂ C₂ fOut.nnm : ℝ≥0∞) + (detK k 0 S₁ W₁ C₁ fSet.nnm : ℝ≥0∞)) e := by
  set σin : Fin (ABr X) → ℕ := Fin.append (Pin n d (encE v.E) (encA v.A) u) 0 with hσin
  rw [FR, RS.den]
  refine Impl.pt_bind (RS.det_point k 0 fSet _) (RS.cost_det_run hset C₁ hc₁ hW₁ k 0) ?_
  rw [hset.exec, RS.den]
  have hri : σin (riF X) = 0 := by simp [hσin, riF, Pin, propB]
  have ho : σin (oF X) = 0 := by simp [hσin, oF]
  have hrf : σin (rfF X) = 0 := by simp [hσin, rfF]
  have hq : ∀ b, Impl ((qRS c₀ X).den k b σin) (proposal d v u) (fun S => Function.update σin (riF X) (encE S))
      (((KPqN k c₀ e₁ n * 2 ^ 53 : ℕ) : ℝ≥0∞) * (((b + 1) ^ 53 : ℕ) : ℝ≥0∞)) e₁ := fun b =>
    Impl.congr_F (qRS_impl v u hn hd ht hm hC he₁ hne hk 0 (fun _ => Nat.zero_le _) b)
      fun S => (upd_riF _ _ _ _ _ _).symm
  have hqA : ∀ b, Impl ((qRS c₀ X).den k b (Function.update σin (rfF X) 1)) (proposal d v u)
      (fun S => Function.update (Function.update σin (rfF X) 1) (riF X) (encE S))
      (((KPqN k c₀ e n * 2 ^ 53 : ℕ) : ℝ≥0∞) * (((b + 1) ^ 53 : ℕ) : ℝ≥0∞)) e := fun b => by
    rw [hσin, upd_rfF]
    refine Impl.congr_F (qRS_impl v u hn hd ht hm hC (by omega) hne hk _ (fun i => ?_) b)
      fun S => (upd_riF _ _ _ _ _ _).symm
    by_cases hi : i = Fin.castAdd X 1
    · subst hi; simp
    · simp [Function.update_of_ne hi]
  have hcB : ∀ b S, (proposal d v u).dist S ≠ 0 → Impl ((cRS).den k b (Function.update σin (riF X) (encE S)))
      (Θ.coinFor d v u S) (fun B => Function.update (Function.update σin (riF X) (encE S)) (oF X) B.toNat)
      (Kc * (((b + 1) ^ cc : ℕ) : ℝ≥0∞)) e₁ := fun b S hS => by
    rw [hσin, upd_riF]; simp only [upd_oF]; exact hc b S hS
  have hcAB : ∀ b S, (proposal d v u).dist S ≠ 0 →
      Impl ((cRS).den k b (Function.update (Function.update σin (rfF X) 1) (riF X) (encE S)))
      (Θ.coinFor d v u S)
      (fun B => Function.update (Function.update (Function.update σin (rfF X) 1) (riF X) (encE S)) (oF X) B.toNat)
      (KcA * (((b + 1) ^ ccA : ℕ) : ℝ≥0∞)) e := fun b S hS => by
    rw [hσin, upd_rfF, upd_riF]; simp only [upd_oF]; exact hcA b S hS
  have hLI : ∀ S : Finset (Fin n), Nat.size (encE S) ≤ n * n + 1 := size_encE_le
  have hsb := sarbfRS_impl k (max 0 (mszOut (Fin.natAdd 15) (Fin.append H₁
      (hIn σin Bt.num.toNat Bt.den ε.num.toNat ε.den))))
    (qRS c₀ X) cRS (riF X) (oF X) (rfF X) (riF_ne_oF X) (riF_ne_rfF X) (oF_ne_rfF X) σin hri ho hrf
    (proposal d v u) (Θ.coinFor d v u) (proposal_mass (d := d) v u hk) (Θ.coinFor_mass (d := d) v u) encE (decE n) decE_encE
    (n * n + 1) hLI _ Kc 53 cc e₁ hq hcB (proposal_cost_ge v u e₁) _ KcA 53 ccA hqA hcAB (proposal_cost_ge v u e)
    Bt ε hBt hε hε1 (by simpa using he) he'
  have hren := Impl.rename (Fin.natAdd_injective _ _) k 0 (sarbfRS (qRS c₀ X) cRS (riF X) (oF X) (rfF X))
    (Fin.append H₁ (hIn σin Bt.num.toNat Bt.den ε.num.toNat ε.den)) (by rw [append_comp_natAdd']; exact hsb)
  have hren' := Impl.congr_F hren (F' := fun o => Fin.append H₁ (sbOut σin (riF X) encE o))
    fun o => merge_natAdd _ _ _
  have hfin := Impl.then_det hren' fOut (fun o _ => hout o) (fun o _ => hW₂ o) hc₂ k 0
  refine hfin.mono (le_of_eq ?_)
  simp only [max_self, max_assoc]

end

end FullParams

end RegularSampling
