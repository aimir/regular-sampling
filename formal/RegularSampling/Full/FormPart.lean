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

end

end FullParams

end RegularSampling
