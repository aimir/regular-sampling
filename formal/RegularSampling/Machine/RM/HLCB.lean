/-
  Certified numerics on the machine: the coin value of a conditional-Bernoulli step.

  Layout: 40 variables, 6 arrays. Variables `0–23` and arrays `0–2` are those of `betaP` (`HLBeta`); further
  `24 c` (candidates), `25 t`, `26 k`, `27 2^{j+1}`, `28 idx`, `29 r'`, `30 r`, `31 w`, `32–39` temporaries;
  arrays `3` (candidate residual indices), `4` (the elementary symmetric polynomials `e_0, …, e_k`).

  This file: the update `e_r += w e_{r−1}` for `r = k, …, 1` (`dpInner`), which adds one weight to the elementary
  symmetric polynomials (`dpStep_esymm`).
-/
import RegularSampling.Machine.RM.HLBeta
import RegularSampling.Analysis.CBApx

namespace RegularSampling

namespace RM

namespace HL

open Num

/-! ### The elementary symmetric polynomials, one weight at a time -/

/-- Adding a weight `w` to `e_0, …, e_k`. -/
def dpStep (w : ℕ) (e : ℕ → ℕ) (k : ℕ) (r : ℕ) : ℕ := if 1 ≤ r ∧ r ≤ k then e r + w * e (r - 1) else e r

theorem dpStep_esymm {ι : Type*} (x : ι → ℕ) (s : Multiset ι) (a : ι) (e : ℕ → ℕ) (k : ℕ)
    (he : ∀ r ≤ k, e r = (s.map x).esymm r) : ∀ r ≤ k, dpStep (x a) e k r = ((a ::ₘ s).map x).esymm r := by
  intro r hr
  unfold dpStep
  rw [Multiset.map_cons]
  rcases r with _ | r
  · simp [he 0 (Nat.zero_le _), Multiset.esymm, Multiset.powersetCard_zero_left]
  · rw [if_pos ⟨by omega, hr⟩, esymm_cons, Nat.add_sub_cancel, he (r + 1) hr, he r (by omega)]

/-- The inner loop: `for r' < k: r := k − r'; e_r := e_r + w e_{r−1}`. -/
def dpInner : HS 40 6 :=
  .loop 29 (.v 26)
    (.seq (.op 30 .sub (.v 26) (.v 29))
      (.seq (.get 33 4 (.v 30))
        (.seq (.op 38 .sub (.v 30) (.c 1))
          (.seq (.get 39 4 (.v 38))
            (.seq (.op 39 .mul (.v 31) (.v 39))
              (.seq (.op 33 .add (.v 33) (.v 39)) (.put 4 (.v 30) (.v 33))))))))

/-- The invariant of the inner loop after `r'` updates: the top `r'` entries are updated. -/
def DpInv (k w : ℕ) (e : ℕ → ℕ) (r' : ℕ) (τ : St 40 6) : Prop :=
  τ.s 26 = k ∧ τ.s 31 = w ∧ τ.s 29 = r' ∧
    ∀ r ≤ k, τ.A 4 r = (if k - r' < r then dpStep w e k r else e r)

theorem dpInner_body (k w : ℕ) (e : ℕ → ℕ) (r' : ℕ) (hr' : r' < k) (τ : St 40 6) (h : DpInv k w e r' τ) :
    DpInv k w e (r' + 1) (HS.body 29 (HS.seq (.op 30 .sub (.v 26) (.v 29))
      (.seq (.get 33 4 (.v 30))
        (.seq (.op 38 .sub (.v 30) (.c 1))
          (.seq (.get 39 4 (.v 38))
            (.seq (.op 39 .mul (.v 31) (.v 39))
              (.seq (.op 33 .add (.v 33) (.v 39)) (.put 4 (.v 30) (.v 33)))))))) τ) := by
  obtain ⟨h26, h31, h29, hA⟩ := h
  set r := k - r' with hr
  have hr1 : 1 ≤ r := by omega
  have hrk : r ≤ k := by omega
  have er : τ.A 4 r = e r := by rw [hA r hrk, if_neg (by omega)]
  have er1 : τ.A 4 (r - 1) = e (r - 1) := by rw [hA (r - 1) (by omega), if_neg (by omega)]
  have hcast : ((k : ℤ) - r').toNat = r := by omega
  have hcast1 : ((r : ℤ) - 1).toNat = r - 1 := by omega
  simp only [HS.body, exec_seq, exec_op, exec_get, exec_put, Arg.eval_v, Arg.eval_c, Op.f]
  refine ⟨?_, ?_, ?_, fun r2 hr2 => ?_⟩
  · simp [setS, setA, Function.update_apply, h26]
  · simp [setS, setA, Function.update_apply, h31]
  · simp [setS, setA, Function.update_apply, h29]
  · have hc2 : ((k : ℤ) - r' - 1).toNat = r - 1 := by omega
    simp [setS, setA, Function.update_apply, h26, h29, h31, hcast, hc2, er, er1]
    by_cases h2 : r2 = r
    · subst h2
      rw [if_pos rfl, if_pos (by omega)]
      unfold dpStep; rw [if_pos ⟨hr1, hrk⟩]; push_cast; ring
    · rw [if_neg h2, hA r2 hr2]
      by_cases h3 : k - r' < r2
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]
    done


/-- **The inner loop**: `e := dpStep w e k`. -/
theorem dpInner_exec (k w : ℕ) (e : ℕ → ℕ) (τ : St 40 6) (h26 : τ.s 26 = k) (h31 : τ.s 31 = w)
    (hA : ∀ r ≤ k, τ.A 4 r = e r) :
    (∀ r ≤ k, (dpInner.exec τ).A 4 r = dpStep w e k r) ∧ (dpInner.exec τ).s 26 = k ∧
      (dpInner.exec τ).s 31 = w := by
  have hN : ((Arg.v 26 : Arg 40).eval (setS τ 29 0).s).toNat = k := by
    simp [setS, Function.update_apply, h26]
  have h0 : DpInv k w e 0 (setS τ 29 0) := by
    refine ⟨by simp [setS, Function.update_apply, h26], by simp [setS, Function.update_apply, h31], by simp,
      fun r hr => ?_⟩
    rw [if_neg (by omega)]; exact hA r hr
  have hres := loop_result 29 (.v 26) _ τ (DpInv k w e) h0 (fun r' σ hr' hσ => by
    rw [hN] at hr'; exact dpInner_body k w e r' hr' σ hσ)
  rw [hN] at hres
  obtain ⟨g26, g31, -, gA⟩ := hres
  refine ⟨fun r hr => ?_, g26, g31⟩
  have := gA r hr
  change (dpInner.exec τ).A 4 r = _ at this
  rcases Nat.eq_zero_or_pos r with h0r | hpos
  · subst h0r
    rw [this, if_neg (by omega)]
    unfold dpStep; rw [if_neg (by omega)]
  · rw [this, if_pos (by omega)]

end HL

end RM

end RegularSampling
