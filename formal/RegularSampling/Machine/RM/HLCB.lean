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


/-! ### The exponential block in this layout -/

def fC : Fin 7 → Fin 40 := ![19, 1, 2, 20, 21, 22, 23]

theorem fC_inj : Function.Injective fC := by decide

def gC : Fin 0 → Fin 6 := Fin.elim0

theorem gC_inj : Function.Injective gC := fun x => x.elim0

/-- `v21 := expFix Q v19 N`. -/
def expC : HS 40 6 := expP.rename fC gC

theorem expC_exec (Q z N : ℕ) (σ : St 40 6) (h19 : σ.s 19 = z) (h1 : σ.s 1 = 2 ^ Q) (h2 : σ.s 2 = N) :
    (expC.exec σ).s 21 = expFix Q z N := by
  unfold expC
  rw [exec_rename fC_inj gC_inj]
  have := (expP_exec Q z N (pull fC gC σ) h19 h1 h2).1
  show Function.extend fC _ _ (fC 4) = _
  rw [fC_inj.extend_apply]
  exact this

/-! ### The elementary symmetric polynomials of the remaining candidates -/

/-- `e := (1, 0, …, 0)`. -/
def initE : HS 40 6 :=
  .seq (.op 32 .add (.v 26) (.c 1)) (.seq (.loop 30 (.v 32) (.put 4 (.v 30) (.c 0))) (.put 4 (.c 0) (.c 1)))

/-- Add the weight of the candidate at position `t + 1 + idx`. -/
def outerBody : HS 40 6 :=
  .seq (.op 33 .add (.v 25) (.c 1)) (.seq (.op 33 .add (.v 33) (.v 28))
    (.seq (.get 36 3 (.v 33)) (.seq (.get 17 1 (.v 36)) (.seq (.op 19 .add (.v 17) (.c 0))
      (.seq expC (.seq (.op 31 .add (.v 21) (.c 0)) dpInner))))))

/-- `e := e(weights of the candidates after position t)`. -/
def dpOuter : HS 40 6 :=
  .seq (.op 32 .sub (.v 24) (.v 25)) (.seq (.op 32 .sub (.v 32) (.c 1)) (.loop 28 (.v 32) outerBody))

/-- The inputs of the coin value. -/
structure CbIn (Q N J : ℕ) {m : ℕ} (uu : Fin m → ℕ) (cl : List (Fin m)) (t k : ℕ) (τ : St 40 6) : Prop where
  hQ : τ.s 1 = 2 ^ Q
  hN : τ.s 2 = N
  hc : τ.s 24 = cl.length
  ht : τ.s 25 = t
  hk : τ.s 26 = k
  hJ : τ.s 27 = J
  hu : ∀ i (hi : i < m), τ.A 1 i = uu ⟨i, hi⟩
  hcl : ∀ i (hi : i < cl.length), τ.A 3 i = (cl[i] : ℕ)

theorem CbIn.of_frame {Q N J m : ℕ} {uu : Fin m → ℕ} {cl : List (Fin m)} {t k : ℕ} {τ τ' : St 40 6}
    (h : CbIn Q N J uu cl t k τ)
    (fr : ∀ x : Fin 40, x ∈ ({1, 2, 24, 25, 26, 27} : Finset (Fin 40)) → τ'.s x = τ.s x)
    (h1 : τ'.A 1 = τ.A 1) (h3 : τ'.A 3 = τ.A 3) : CbIn Q N J uu cl t k τ' :=
  ⟨(fr 1 (by decide)).trans h.hQ, (fr 2 (by decide)).trans h.hN, (fr 24 (by decide)).trans h.hc,
    (fr 25 (by decide)).trans h.ht, (fr 26 (by decide)).trans h.hk, (fr 27 (by decide)).trans h.hJ,
    fun i hi => by rw [h1]; exact h.hu i hi, fun i hi => by rw [h3]; exact h.hcl i hi⟩

theorem initE_exec {Q N J m : ℕ} {uu : Fin m → ℕ} {cl : List (Fin m)} {t k : ℕ} (τ : St 40 6)
    (h : CbIn Q N J uu cl t k τ) :
    CbIn Q N J uu cl t k (initE.exec τ) ∧ ∀ r ≤ k, (initE.exec τ).A 4 r = if r = 0 then 1 else 0 := by
  set τ1 := setS τ 32 (τ.s 26 + 1) with hτ1
  have hN : ((Arg.v 32 : Arg 40).eval (setS τ1 30 0).s).toNat = k + 1 := by
    simp [τ1, setS, Function.update_apply, h.hk]
  let Inv : ℕ → St 40 6 → Prop := fun r τ' => (∀ x : Fin 40, x ≠ 30 → τ'.s x = τ1.s x) ∧
    τ'.A 1 = τ1.A 1 ∧ τ'.A 3 = τ1.A 3 ∧ τ'.s 30 = r ∧ ∀ r' < r, τ'.A 4 r' = 0
  have hres := loop_result 30 (.v 32) (.put 4 (.v 30) (.c 0)) τ1 Inv
    ⟨fun x hx => by simp [setS, Function.update_of_ne hx], rfl, rfl, by simp,
      fun r' h' => absurd h' (Nat.not_lt_zero _)⟩
    (fun r τ' _ hτ => by
      obtain ⟨hx, hA1, hA3, h30, hA4⟩ := hτ
      refine ⟨fun x hx' => ?_, ?_, ?_, ?_, fun r' hr' => ?_⟩
      · simp only [HS.body, exec_put, setS, setA, Function.update_of_ne hx']; exact hx x hx'
      · simp [HS.body, setS, setA, Function.update_apply, hA1]
      · simp [HS.body, setS, setA, Function.update_apply, hA3]
      · simp [HS.body, setS, setA, h30]
      · simp only [HS.body, exec_put, setS_A, setA, Arg.eval_v, Arg.eval_c, h30, Int.toNat_natCast,
          Function.update_apply]
        by_cases e : r' = r
        · subst e; simp
        · simp [e, hA4 r' (by omega)])
  rw [hN] at hres
  obtain ⟨hx, hA1, hA3, -, hA4⟩ := hres
  set τ2 := (HS.loop 30 (.v 32) (.put 4 (.v 30) (.c 0))).exec τ1
  have e : initE.exec τ = setA τ2 4 0 1 := rfl
  rw [e]
  refine ⟨h.of_frame (fun x hx' => ?_) ?_ ?_, fun r hr => ?_⟩
  · rw [show (setA τ2 4 0 1).s x = τ2.s x from rfl, hx x (by fin_cases hx' <;> decide)]
    fin_cases hx' <;> simp [τ1, setS, Function.update_apply]
  · simp [setA, Function.update_apply, hA1, τ1, setS]
  · simp [setA, Function.update_apply, hA3, τ1, setS]
  · simp only [setA, Function.update_apply]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · simp [hr0, hA4 r (by omega)]


/-- The weights. -/
def wX (Q N : ℕ) {m : ℕ} (uu : Fin m → ℕ) (i : Fin m) : ℕ := expFix Q (uu i) N

/-- The invariant of the outer loop. -/
def OutInv (Q N J : ℕ) {m : ℕ} (uu : Fin m → ℕ) (cl : List (Fin m)) (t k q : ℕ) (τ : St 40 6) : Prop :=
  CbIn Q N J uu cl t k τ ∧ τ.s 28 = q ∧
    ∀ r ≤ k, τ.A 4 r = ((((cl.drop (t + 1)).take q : List (Fin m)) : Multiset (Fin m)).map (wX Q N uu)).esymm r

theorem take_succ_coe {α : Type*} (l : List α) (q : ℕ) (hq : q < l.length) :
    (((l.take (q + 1)) : List α) : Multiset α) = l[q] ::ₘ ((l.take q : List α) : Multiset α) := by
  rw [List.take_succ, List.getElem?_eq_getElem hq]
  show ((List.take q l ++ [l[q]] : List α) : Multiset α) = _
  rw [Multiset.cons_coe]
  exact Multiset.coe_eq_coe.2 (List.perm_append_singleton _ _)

theorem outerBody_exec {Q N J m : ℕ} (uu : Fin m → ℕ) (cl : List (Fin m)) (t k q : ℕ)
    (hq : q < cl.length - (t + 1)) (τ : St 40 6) (h : OutInv Q N J uu cl t k q τ) :
    OutInv Q N J uu cl t k (q + 1) (HS.body 28 outerBody τ) := by
  obtain ⟨hin, h28, hA4⟩ := h
  set pos := t + 1 + q with hpos
  have hposl : pos < cl.length := by omega
  set i : Fin m := cl[pos] with hi
  set w := wX Q N uu i with hw
  -- the prefix
  set τ1 := setS (setS τ 33 (τ.s 25 + 1)) 33 ((setS τ 33 (τ.s 25 + 1)).s 33 + (setS τ 33 (τ.s 25 + 1)).s 28)
  have t33 : τ1.s 33 = pos := by simp [τ1, setS, Function.update_apply, hin.ht, h28, hpos]
  set τ2 := setS τ1 36 (τ1.A 3 (τ1.s 33).toNat)
  have t36 : τ2.s 36 = (i : ℕ) := by
    simp only [τ2, setS_s_self, t33, Int.toNat_natCast]
    simp [τ1, setS, hin.hcl pos hposl, hi]
  set τ3 := setS τ2 17 (τ2.A 1 (τ2.s 36).toNat)
  have t17 : τ3.s 17 = uu i := by
    simp only [τ3, setS_s_self, t36, Int.toNat_natCast]
    simp [τ2, τ1, setS, hin.hu i i.isLt]
  set τ4 := setS τ3 19 (τ3.s 17 + 0)
  have hE := expC_exec Q (uu i) N τ4 (by simp [τ4, t17]) (by simp [τ4, τ3, τ2, τ1, setS, Function.update_apply, hin.hQ])
    (by simp [τ4, τ3, τ2, τ1, setS, Function.update_apply, hin.hN])
  set τ5 := expC.exec τ4
  have f5 : ∀ x : Fin 40, expC.wS x = false → τ5.s x = τ4.s x := fun x hx => exec_s_frame x expC τ4 hx
  have f5A : τ5.A = τ4.A := funext fun A => exec_A_frame A expC τ4 (by fin_cases A <;> decide)
  set τ6 := setS τ5 31 (τ5.s 21 + 0)
  have e : outerBody.exec τ = dpInner.exec τ6 := rfl
  have g26 : τ6.s 26 = k := by
    simp only [τ6, setS_s_ne _ (by decide : (26 : Fin 40) ≠ 31)]
    rw [f5 26 (by decide)]; simp [τ4, τ3, τ2, τ1, setS, Function.update_apply, hin.hk]
  have g31 : τ6.s 31 = w := by simp [τ6, hE, hw, wX]
  have gA : τ6.A = τ.A := by simp [τ6, f5A, τ4, τ3, τ2, τ1, setS]
  obtain ⟨d4, d26, d31⟩ := dpInner_exec k w _ τ6 g26 g31 (fun r hr => by rw [gA]; exact hA4 r hr)
  have fr : ∀ x : Fin 40, x ∈ ({1, 2, 24, 25, 26, 27, 28} : Finset (Fin 40)) →
      (outerBody.exec τ).s x = τ.s x := fun x hx => by
    rw [exec_s_frame x outerBody τ (by fin_cases hx <;> decide)]
  have frA : ∀ A : Fin 6, A ≠ 4 → (outerBody.exec τ).A A = τ.A A := fun A hA => by
    rw [exec_A_frame A outerBody τ (by fin_cases A <;> simp_all <;> decide)]
  unfold OutInv
  simp only [HS.body]
  refine ⟨hin.of_frame (fun x hx => ?_) ?_ ?_, ?_, fun r hr => ?_⟩
  · rw [setS_s_ne _ (by fin_cases hx <;> decide)]
    exact fr x (by fin_cases hx <;> decide)
  · simp only [setS_A]; exact frA 1 (by decide)
  · simp only [setS_A]; exact frA 3 (by decide)
  · simp [fr 28 (by decide), h28]
  · simp only [setS_A]
    rw [e, d4 r hr, take_succ_coe _ q (by rw [List.length_drop]; omega)]
    have hget : (cl.drop (t + 1))[q]'(by rw [List.length_drop]; omega) = i := by
      simp [hi, hpos, List.getElem_drop]
    rw [hget]
    have := dpStep_esymm (wX Q N uu) ((List.take q (List.drop (t + 1) cl) : List (Fin m)) : Multiset (Fin m)) i _ k
      (fun r hr => rfl) r hr
    rw [Multiset.map_coe] at this
    exact_mod_cast this


theorem dpOuter_exec {Q N J m : ℕ} (uu : Fin m → ℕ) (cl : List (Fin m)) (t k : ℕ) (ht : t < cl.length)
    (τ : St 40 6) (hin : CbIn Q N J uu cl t k τ) (h4 : ∀ r ≤ k, τ.A 4 r = if r = 0 then 1 else 0) :
    CbIn Q N J uu cl t k (dpOuter.exec τ) ∧
      ∀ r ≤ k, (dpOuter.exec τ).A 4 r = (((cl.drop (t + 1) : List (Fin m)) : Multiset (Fin m)).map (wX Q N uu)).esymm r := by
  set τ1 := (HS.seq (.op 32 .sub (.v 24) (.v 25)) (.op 32 .sub (.v 32) (.c 1)) : HS 40 6).exec τ
  have e : dpOuter.exec τ = (HS.loop 28 (.v 32) outerBody).exec τ1 := rfl
  have h1 : CbIn Q N J uu cl t k τ1 := hin.of_frame (fun x hx => by
    fin_cases hx <;> simp [τ1, setS, Function.update_apply]) rfl rfl
  have hN : ((Arg.v 32 : Arg 40).eval (setS τ1 28 0).s).toNat = cl.length - (t + 1) := by
    simp [τ1, setS, Function.update_apply, hin.hc, hin.ht, Op.f]; omega
  have h0 : OutInv Q N J uu cl t k 0 (setS τ1 28 0) := by
    refine ⟨h1.of_frame (fun x hx => by fin_cases hx <;> simp [setS, Function.update_apply]) rfl rfl, by simp,
      fun r hr => ?_⟩
    simp only [setS_A, List.take_zero, Multiset.coe_nil, Multiset.map_zero]
    rw [show τ1.A 4 r = τ.A 4 r from rfl, h4 r hr]
    rcases r with _ | r
    · simp [Multiset.esymm, Multiset.powersetCard_zero_left]
    · simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  have hres := loop_result 28 (.v 32) outerBody τ1 (OutInv Q N J uu cl t k) h0 (fun q σ hq hσ => by
    rw [hN] at hq; exact outerBody_exec uu cl t k q hq σ hσ)
  rw [hN, ← e] at hres
  obtain ⟨hin', -, hA⟩ := hres
  refine ⟨hin', fun r hr => ?_⟩
  rw [hA r hr, List.take_of_length_le (by rw [List.length_drop])]

/-- The final block: `a := cl[t]`, `N := w_a e_{k−1}`, `D := e_k + N`, `A := (2^{j+1} N + D)/(2D)`. -/
def finalB : HS 40 6 :=
  .seq (.get 36 3 (.v 25)) (.seq (.get 17 1 (.v 36)) (.seq (.op 19 .add (.v 17) (.c 0)) (.seq expC
    (.seq (.op 31 .add (.v 21) (.c 0)) (.seq (.op 38 .sub (.v 26) (.c 1)) (.seq (.get 39 4 (.v 38))
      (.seq (.op 34 .mul (.v 31) (.v 39)) (.seq (.get 33 4 (.v 26)) (.seq (.op 35 .add (.v 33) (.v 34))
        (.seq (.op 37 .mul (.v 27) (.v 34)) (.seq (.op 37 .add (.v 37) (.v 35)) (.seq (.op 38 .mul (.c 2) (.v 35))
          (.op 37 .div (.v 37) (.v 38))))))))))))))

/-- **The coin value of a conditional-Bernoulli step.** -/
def cbVal : HS 40 6 := .seq initE (.seq dpOuter finalB)

theorem cbVal_exec {Q N m : ℕ} (j : ℕ) (uu : Fin m → ℕ) (cl : List (Fin m)) (t k : ℕ) (ht : t < cl.length)
    (hk : 1 ≤ k) (τ : St 40 6) (hin : CbIn Q N (2 ^ (j + 1)) uu cl t k τ) :
    (cbVal.exec τ).s 37 = cbA (wX Q N uu) cl[t] (cl.drop (t + 1)) k j := by
  obtain ⟨hin1, hA1⟩ := initE_exec τ hin
  obtain ⟨hin2, hA2⟩ := dpOuter_exec uu cl t k ht _ hin1 hA1
  set τ2 := dpOuter.exec (initE.exec τ)
  have e : cbVal.exec τ = finalB.exec τ2 := rfl
  rw [e]
  set a : Fin m := cl[t]
  set rest := cl.drop (t + 1)
  set x := wX Q N uu
  -- the weight of `a`
  set σ1 := setS (setS (setS τ2 36 (τ2.A 3 (τ2.s 25).toNat)) 17
    ((setS τ2 36 (τ2.A 3 (τ2.s 25).toNat)).A 1 ((setS τ2 36 (τ2.A 3 (τ2.s 25).toNat)).s 36).toNat)) 19
    ((setS (setS τ2 36 (τ2.A 3 (τ2.s 25).toNat)) 17
      ((setS τ2 36 (τ2.A 3 (τ2.s 25).toNat)).A 1 ((setS τ2 36 (τ2.A 3 (τ2.s 25).toNat)).s 36).toNat)).s 17 + 0)
  have s19 : σ1.s 19 = uu a := by
    simp [σ1, setS, hin2.ht, hin2.hcl t ht, hin2.hu a a.isLt, a]
  have hE := expC_exec Q (uu a) N σ1 s19 (by simp [σ1, setS, Function.update_apply, hin2.hQ])
    (by simp [σ1, setS, Function.update_apply, hin2.hN])
  set σ2 := expC.exec σ1
  have f2 : ∀ x : Fin 40, expC.wS x = false → σ2.s x = σ1.s x := fun x hx => exec_s_frame x expC σ1 hx
  have f2A : σ2.A = σ1.A := funext fun A => exec_A_frame A expC σ1 (by fin_cases A <;> decide)
  have g26 : σ2.s 26 = k := by rw [f2 26 (by decide)]; simp [σ1, setS, Function.update_apply, hin2.hk]
  have g27 : σ2.s 27 = 2 ^ (j + 1) := by rw [f2 27 (by decide)]; simp [σ1, setS, Function.update_apply, hin2.hJ]
  have g4 : σ2.A 4 = τ2.A 4 := by rw [f2A]; simp [σ1, setS]
  have ek1 : σ2.A 4 (k - 1) = ((rest : Multiset (Fin m)).map x).esymm (k - 1) := by
    rw [g4, hA2 (k - 1) (by omega)]
  have ek : σ2.A 4 k = ((rest : Multiset (Fin m)).map x).esymm k := by rw [g4, hA2 k le_rfl]
  have e2 : finalB.exec τ2 = (HS.seq (.op 31 .add (.v 21) (.c 0)) (.seq (.op 38 .sub (.v 26) (.c 1))
      (.seq (.get 39 4 (.v 38)) (.seq (.op 34 .mul (.v 31) (.v 39)) (.seq (.get 33 4 (.v 26))
        (.seq (.op 35 .add (.v 33) (.v 34)) (.seq (.op 37 .mul (.v 27) (.v 34)) (.seq (.op 37 .add (.v 37) (.v 35))
          (.seq (.op 38 .mul (.c 2) (.v 35)) (.op 37 .div (.v 37) (.v 38)))))))))) : HS 40 6).exec σ2 := rfl
  rw [e2]
  have hk1 : ((k : ℤ) - 1).toNat = k - 1 := by omega
  simp only [exec_seq, exec_op, exec_get, Arg.eval_v, Arg.eval_c, Op.f, setS_s_self]
  simp [setS, Function.update_apply, g26, g27, hE, hk1, ek1, ek]
  -- the arithmetic of `cbA`
  have hcons : ((((a :: rest : List (Fin m)) : Multiset (Fin m))).map x).esymm k =
      ((rest : Multiset (Fin m)).map x).esymm k + x a * ((rest : Multiset (Fin m)).map x).esymm (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [← Multiset.cons_coe, Multiset.map_cons, esymm_cons, Nat.add_sub_cancel]
  unfold cbA
  rw [hcons]
  push_cast
  rw [Multiset.map_coe]
  rfl

end HL

end RM

end RegularSampling
