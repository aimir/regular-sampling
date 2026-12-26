/-
  Certified numerics on the machine: the moments program of `F_p` (layout `HS 96 24`).

  `momPre` fills the tables of powers of two (array `16`), of `T^i` (array `17`) and of `bpc` (array `18`);
  `momLoop` computes `numMuM s` for `s ≤ r₀` into array `13`: for each tuple index `τ < T^s` it fills the pair
  weights (array `14`), the Wick table over masks (array `15`) and adds the term.
-/
import RegularSampling.Machine.RM.FpMom

namespace RegularSampling

namespace RM

namespace HL

open Num Finset IM.CumAux

/-! ### The programs -/

section Progs

variable (ℓ₀ r₀ : ℕ)

def tauB : HS 96 24 :=
  .seq (tabP 62 44 14 76 (cvEnt ℓ₀ r₀)) (.seq (tabP 63 45 15 76 (hEnt (r₀ * ℓ₀))) (asgP 61 76 (termE ℓ₀)))

def momS : HS 96 24 := .seq (asgP 60 76 (qg 17 (qv 56))) (foldL .add 0 59 57 60 61 (tauB ℓ₀ r₀))

def momLoop : HS 96 24 :=
  .seq (asgP 46 76 (qc ((r₀ + 1 : ℕ) : ℤ))) (.loop 56 (.v 46) (.seq (momS ℓ₀ r₀) (.put 13 (.v 56) (.v 59))))

def momPre : HS 96 24 :=
  .seq (asgP 44 76 (qc ((r₀ * ℓ₀ * (r₀ * ℓ₀) : ℕ) : ℤ))) (.seq (asgP 45 76 (qc ((2 ^ (r₀ * ℓ₀) : ℕ) : ℤ)))
    (.seq (asgP 46 76 (qc ((r₀ * ℓ₀ + 2 : ℕ) : ℤ))) (.seq (tabP 47 46 16 76 powEnt)
      (.seq (asgP 46 76 (qc ((r₀ + 1 : ℕ) : ℤ))) (.seq (tabP 47 46 17 76 (tpEnt ℓ₀))
        (.seq (asgP 46 76 (qc ((ℓ₀ * (ℓ₀ + 3) : ℕ) : ℤ))) (tabP 47 46 18 76 (bpcEnt ℓ₀))))))))

/-- **The moments program.** -/
def momP : HS 96 24 := .seq (momPre ℓ₀ r₀) (momLoop ℓ₀ r₀)

end Progs

/-! ### Static checks -/

section Checks

variable (ℓ₀ r₀ : ℕ)

theorem cvEnt_chk : (cvEnt ℓ₀ r₀).gv 76 = true ∧ (cvEnt ℓ₀ r₀).lc 1 = true ∧ 76 + (cvEnt ℓ₀ r₀).dep ≤ 96 ∧
    (cvEnt ℓ₀ r₀).ni = true := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  simp [cvEnt, ownE, LsE, LfE, JfE, KfE, dgE, Tx, cvSum, aE, qT, qdv, qo, qL, qc, qI, ql, qS, qv, qs, qa, qm, qg,
    Ex.dep]

theorem hEnt_chk (r₀ ℓ₀ : ℕ) : (hEnt (r₀ * ℓ₀)).gv 76 = true ∧ (hEnt (r₀ * ℓ₀)).lc 1 = true ∧
    76 + (hEnt (r₀ * ℓ₀)).dep ≤ 96 ∧ (hEnt (r₀ * ℓ₀)).ni = true := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  simp [hEnt, lowE, hCond, powE, qT, qdv, qo, qL, qc, qI, ql, qe, qS, qv, qs, qa, qm, qg, Ex.dep]

theorem termE_chk : (termE ℓ₀).gv 76 = true ∧ (termE ℓ₀).lc 0 = true ∧ 76 + (termE ℓ₀).dep ≤ 96 ∧
    (termE ℓ₀).ni = true := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  simp [termE, rhoBody, LsE, LfE, JfE, KfE, dgE, Tx, powE, qT, qdv, qo, qL, qc, qI, ql, qe, qS, qP, qv, qs, qa,
    qm, qg, Ex.dep]

theorem tabs_chk : powEnt.gv 76 = true ∧ powEnt.lc 1 = true ∧ 76 + powEnt.dep ≤ 96 ∧ powEnt.ni = true ∧
    (tpEnt ℓ₀).gv 76 = true ∧ (tpEnt ℓ₀).lc 1 = true ∧ 76 + (tpEnt ℓ₀).dep ≤ 96 ∧ (tpEnt ℓ₀).ni = true ∧
    (bpcEnt ℓ₀).gv 76 = true ∧ (bpcEnt ℓ₀).lc 1 = true ∧ 76 + (bpcEnt ℓ₀).dep ≤ 96 ∧ (bpcEnt ℓ₀).ni = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩ <;>
  simp [powEnt, tpEnt, bpcEnt, Tx, qT, qdv, qo, qL, qc, qI, ql, qe, qS, qP, qv, qs, qa, qm, qg, Ex.dep]

end Checks

/-! ### Invariants -/

section Inv

/-- The inputs of the moments. -/
structure MomCtx (m Q : ℕ) (D : ℤ) (a : ℕ → ℕ → ℕ) (Ad : ℕ → ℕ → ℤ) (σ : St 96 24) : Prop where
  hm : σ.s 0 = m
  hQ : σ.s 40 = Q
  hD : σ.s 43 = D
  ha : ∀ j < m, ∀ k < m, σ.A 7 (j * m + k) = a j k
  hA : ∀ j < m, ∀ k < m, σ.A 9 (j * m + k) = Ad j k

/-- The tables of the moments. -/
structure MomTab (ℓ₀ r₀ m : ℕ) (σ : St 96 24) : Prop where
  hTP : ∀ k ≤ r₀, σ.A 17 k = ((tT m ℓ₀ ^ k : ℕ) : ℤ)
  hPOW : ∀ i ≤ r₀ * ℓ₀ + 1, σ.A 16 i = 2 ^ i
  hB : ∀ n < ℓ₀, ∀ t < ℓ₀ + 3, σ.A 18 (n * (ℓ₀ + 3) + t) = bpc n t
  h44 : σ.s 44 = ((r₀ * ℓ₀ * (r₀ * ℓ₀) : ℕ) : ℤ)
  h45 : σ.s 45 = ((2 ^ (r₀ * ℓ₀) : ℕ) : ℤ)

variable {ℓ₀ r₀ m Q : ℕ} {D : ℤ} {a : ℕ → ℕ → ℕ} {Ad : ℕ → ℕ → ℤ}

theorem MomCtx.of {σ τ : St 96 24} (h : MomCtx m Q D a Ad σ) (h0 : τ.s 0 = σ.s 0) (h40 : τ.s 40 = σ.s 40)
    (h43 : τ.s 43 = σ.s 43) (h7 : τ.A 7 = σ.A 7) (h9 : τ.A 9 = σ.A 9) : MomCtx m Q D a Ad τ :=
  ⟨h0.trans h.hm, h40.trans h.hQ, h43.trans h.hD, fun j hj k hk => by rw [h7]; exact h.ha j hj k hk,
    fun j hj k hk => by rw [h9]; exact h.hA j hj k hk⟩

theorem MomTab.of {σ τ : St 96 24} (h : MomTab ℓ₀ r₀ m σ) (h44 : τ.s 44 = σ.s 44) (h45 : τ.s 45 = σ.s 45)
    (h16 : τ.A 16 = σ.A 16) (h17 : τ.A 17 = σ.A 17) (h18 : τ.A 18 = σ.A 18) : MomTab ℓ₀ r₀ m τ :=
  ⟨fun k hk => by rw [h17]; exact h.hTP k hk, fun i hi => by rw [h16]; exact h.hPOW i hi,
    fun n hn t ht => by rw [h18]; exact h.hB n hn t ht, h44.trans h.h44, h45.trans h.h45⟩

/-- The state of round `(s, τ)`. -/
def TauP (ℓ₀ r₀ m Q : ℕ) (D : ℤ) (a : ℕ → ℕ → ℕ) (Ad : ℕ → ℕ → ℤ) (s t : ℕ) (σ : St 96 24) : Prop :=
  MomCtx m Q D a Ad σ ∧ MomTab ℓ₀ r₀ m σ ∧ σ.s 56 = s ∧ σ.s 57 = t ∧ s ≤ r₀ ∧ t < tT m ℓ₀ ^ s

theorem TauP.st {s t : ℕ} {σ : St 96 24} (h : TauP ℓ₀ r₀ m Q D a Ad s t σ) : MomSt ℓ₀ r₀ m Q D a Ad s t σ :=
  ⟨h.1.hm, h.1.hQ, h.1.hD, h.2.2.1, h.2.2.2.1, h.1.ha, h.1.hA, h.2.1.hTP, h.2.1.hPOW, h.2.1.hB, h.2.2.2.2.1,
    h.2.2.2.2.2⟩

/-- `TauP` survives writes to variables other than its own and to arrays other than its own. -/
theorem TauP.of {s t : ℕ} {σ τ : St 96 24} (h : TauP ℓ₀ r₀ m Q D a Ad s t σ)
    (hv : ∀ y : Fin 96, y = 0 ∨ y = 40 ∨ y = 43 ∨ y = 44 ∨ y = 45 ∨ y = 56 ∨ y = 57 → τ.s y = σ.s y)
    (hA : ∀ B : Fin 24, B = 7 ∨ B = 9 ∨ B = 16 ∨ B = 17 ∨ B = 18 → τ.A B = σ.A B) :
    TauP ℓ₀ r₀ m Q D a Ad s t τ :=
  ⟨h.1.of (hv 0 (by simp)) (hv 40 (by simp)) (hv 43 (by simp)) (hA 7 (by simp)) (hA 9 (by simp)),
    h.2.1.of (hv 44 (by simp)) (hv 45 (by simp)) (hA 16 (by simp)) (hA 17 (by simp)) (hA 18 (by simp)),
    (hv 56 (by simp)).trans h.2.2.1, (hv 57 (by simp)).trans h.2.2.2.1, h.2.2.2.2⟩

end Inv

theorem cvM_congr (m ℓ₀ s : ℕ) {A A' : ℕ → ℕ → ℤ} (hm : 0 < m) (h : ∀ j < m, ∀ k < m, A j k = A' j k) (τ x y : ℕ) :
    cvM m ℓ₀ s A τ x y = cvM m ℓ₀ s A' τ x y := by
  unfold cvM
  have hJ : ∀ o, tJf m ℓ₀ τ o < m := fun o => Nat.mod_lt _ hm
  have hK : ∀ o, tKf m ℓ₀ τ o < m := fun o => Nat.mod_lt _ hm
  simp only [h _ (hJ _) _ (hJ _), h _ (hJ _) _ (hK _), h _ (hK _) _ (hJ _), h _ (hK _) _ (hK _)]

/-! ### One round -/

/-- The bounds on `O`. -/
structure MomO (ℓ₀ r₀ K μ O : ℕ) : Prop where
  hcv : (2 : ℤ) ^ (μ * (cvEnt ℓ₀ r₀).WA K) < O
  hh : (2 : ℤ) ^ (μ * (hEnt (r₀ * ℓ₀)).WA K) < O
  ht : (2 : ℤ) ^ (μ * (termE ℓ₀).WA K) < O
  hpw : (2 : ℤ) ^ (μ * powEnt.WA K) < O
  htp : (2 : ℤ) ^ (μ * (tpEnt ℓ₀).WA K) < O
  hbp : (2 : ℤ) ^ (μ * (bpcEnt ℓ₀).WA K) < O
  hc : (2 : ℤ) ^ (μ * 2) < O
  hM : (2 : ℤ) ^ μ * 2 ^ (μ * (termE ℓ₀).W K) < O

theorem MomO.hμ {ℓ₀ r₀ K μ O : ℕ} (H : MomO ℓ₀ r₀ K μ O) : 2 ^ μ < O := by
  have := lt_of_le_of_lt (two_pow_mono (show μ ≤ μ * 2 by omega)) H.hc
  exact_mod_cast this

theorem TauP.frame {ℓ₀ r₀ m Q : ℕ} {D : ℤ} {a : ℕ → ℕ → ℕ} {Ad : ℕ → ℕ → ℤ} {s t : ℕ} {σ τ : St 96 24}
    (h : TauP ℓ₀ r₀ m Q D a Ad s t σ) {x : Fin 96} {Aw : Fin 24}
    (hx : x ≠ 0 ∧ x ≠ 40 ∧ x ≠ 43 ∧ x ≠ 44 ∧ x ≠ 45 ∧ x ≠ 56 ∧ x ≠ 57)
    (hAw : Aw ≠ 7 ∧ Aw ≠ 9 ∧ Aw ≠ 16 ∧ Aw ≠ 17 ∧ Aw ≠ 18)
    (hs : ∀ y : Fin 96, y.val < 76 → y ≠ x → τ.s y = σ.s y) (hA : ∀ B, B ≠ Aw → τ.A B = σ.A B) :
    TauP ℓ₀ r₀ m Q D a Ad s t τ := by
  refine h.of (fun y hy => hs y ?_ ?_) (fun B hB => hA B ?_)
  · rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> intro e <;> subst e <;> simp_all
  · rcases hB with rfl | rfl | rfl | rfl | rfl <;> intro e <;> subst e <;> simp_all

theorem wick_le_mu {Kp Bd μ : ℕ} (hBd : 1 ≤ Bd) (hH : (Kp * (4 * Bd)) ^ Kp ≤ 2 ^ μ) (cv : ℕ → ℕ → ℤ)
    (hcv : ∀ x y, |cv x y| ≤ 4 * Bd) (Z : ℕ) : |wickC cv (bset Kp Z)| ≤ 2 ^ μ := by
  have hc : (bset Kp Z).card ≤ Kp := by
    calc (bset Kp Z).card ≤ (range Kp).card := card_le_card (filter_subset _ _)
      _ = Kp := card_range _
  refine (wickC_abs_le cv (M := 4 * Bd) (by exact_mod_cast (show 1 ≤ 4 * Bd by omega)) hcv _).trans ?_
  have h1 : (((bset Kp Z).card : ℤ) * (4 * Bd)) ^ (bset Kp Z).card ≤ ((Kp : ℤ) * (4 * Bd)) ^ (bset Kp Z).card :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)) _
  by_cases hK0 : Kp = 0
  · subst hK0; simp at hc; rw [hc]; simp only [card_empty, CharP.cast_eq_zero, zero_mul, pow_zero]
    exact_mod_cast Nat.one_le_two_pow
  have h2 : ((Kp : ℤ) * (4 * Bd)) ^ (bset Kp Z).card ≤ ((Kp : ℤ) * (4 * Bd)) ^ Kp :=
    pow_le_pow_right₀ (by
      have : (1 : ℤ) ≤ Kp := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hK0
      have : (1 : ℤ) ≤ 4 * Bd := by exact_mod_cast (show 1 ≤ 4 * Bd by omega)
      nlinarith) hc
  exact h1.trans (h2.trans (by exact_mod_cast hH))

/-- The operation count of a round. -/
def tauS (ℓ₀ r₀ K L : ℕ) : ℕ :=
  (20 + r₀ * ℓ₀ * (r₀ * ℓ₀) * ((cvEnt ℓ₀ r₀).cb K L + 160 + 12 * L + 12)) +
    ((20 + 2 ^ (r₀ * ℓ₀) * ((hEnt (r₀ * ℓ₀)).cb K L + 160 + 12 * L + 12)) + ((termE ℓ₀).cb K L + 80))

/-- **One round**: the term of `τ`, with its bound. -/
theorem tauB_HT {O : ℕ} (hO1 : 1 ≤ O) {ℓ₀ r₀ m Q : ℕ} {D : ℤ} {a : ℕ → ℕ → ℕ} {Ad : ℕ → ℕ → ℤ} {Bd L K μ : ℕ}
    (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) (HO : MomO ℓ₀ r₀ K μ O) (s t : ℕ) :
    HT O L (TauP ℓ₀ r₀ m Q D a Ad s t) (tauB ℓ₀ r₀)
      (fun σ => (TauP ℓ₀ r₀ m Q D a Ad s t σ ∧ |termM m ℓ₀ s Ad D Q a t| ≤ 2 ^ (μ * (termE ℓ₀).W K)) ∧
        σ.s 61 = termM m ℓ₀ s Ad D Q a t) (tauS ℓ₀ r₀ K L) := by
  have hμ1 : 1 ≤ μ := by have := B.hPμ; omega
  have hμO := HO.hμ
  have hKp1 : 1 ≤ r₀ * ℓ₀ := by have := B.hr; have := B.hℓ; nlinarith
  have hKK : r₀ * ℓ₀ * (r₀ * ℓ₀) ≤ 2 ^ μ :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) (le_trans (le_of_eq (sq _).symm) B.hcμ)
  have h2K : 2 ^ (r₀ * ℓ₀) ≤ 2 ^ μ := Nat.pow_le_pow_right (by norm_num) (by have := B.hPμ; omega)
  set F₁ : ℕ → ℤ := fun j => cvM m ℓ₀ s Ad t (j / (r₀ * ℓ₀)) (j % (r₀ * ℓ₀)) with hF₁
  set F₂ : ℕ → ℤ := fun Z => wickC (cvM m ℓ₀ s Ad t) (bset (r₀ * ℓ₀) Z) with hF₂
  have hcvb : ∀ x y, |cvM m ℓ₀ s Ad t x y| ≤ 4 * Bd := fun x y =>
    cvM_abs_le m ℓ₀ s Ad (fun j k hj hk => B.hAd j hj k hk) B.hm0 t x y
  -- the pair weights
  have h1 : HT O L (TauP ℓ₀ r₀ m Q D a Ad s t) (tabP 62 44 14 76 (cvEnt ℓ₀ r₀))
      (fun σ => TauP ℓ₀ r₀ m Q D a Ad s t σ ∧ ∀ j < r₀ * ℓ₀ * (r₀ * ℓ₀), σ.A 14 j = F₁ j)
      (20 + r₀ * ℓ₀ * (r₀ * ℓ₀) * ((cvEnt ℓ₀ r₀).cb K L + 160 + 12 * L + 12)) := by
    obtain ⟨cg, cl, cd, cn⟩ := cvEnt_chk ℓ₀ r₀
    refine tab_HT hO1 76 K 76 62 44 14 (cvEnt ℓ₀ r₀) _ F₁ _ cg cl le_rfl (by decide) (by decide) cd
      (fun τ h => h.2.1.h44) (by omega) B.hLK
      (fun σ τ h hs hA => h.frame (by decide) (by decide) hs hA) fun j hj σ h hx _ => ?_
    have hjμ : j ≤ 2 ^ μ := by omega
    refine ⟨Ex.ok_of_sdW cn hμ1 (Ex.envB1 μ) B.hKμ (Sd_cvEnt h.st B j) (Ex.env1 hjμ) HO.hcv, ?_⟩
    rw [ev_cvEnt h.1.hm h.2.2.2.1 h.2.2.1 (fun k hk => h.2.1.hTP k (by have := h.2.2.2.2.1; omega)) j]
    exact cvM_congr m ℓ₀ s B.hm0 (fun j hj k hk => h.1.hA j hj k hk) t _ _
  -- the Wick table
  have h2 : HT O L (fun σ => TauP ℓ₀ r₀ m Q D a Ad s t σ ∧ ∀ j < r₀ * ℓ₀ * (r₀ * ℓ₀), σ.A 14 j = F₁ j)
      (tabP 63 45 15 76 (hEnt (r₀ * ℓ₀)))
      (fun σ => (TauP ℓ₀ r₀ m Q D a Ad s t σ ∧ ∀ j < r₀ * ℓ₀ * (r₀ * ℓ₀), σ.A 14 j = F₁ j) ∧
        ∀ Z < 2 ^ (r₀ * ℓ₀), σ.A 15 Z = F₂ Z)
      (20 + 2 ^ (r₀ * ℓ₀) * ((hEnt (r₀ * ℓ₀)).cb K L + 160 + 12 * L + 12)) := by
    obtain ⟨cg, cl, cd, cn⟩ := hEnt_chk r₀ ℓ₀
    refine tab_HT hO1 76 K 76 63 45 15 (hEnt (r₀ * ℓ₀)) _ F₂ _ cg cl le_rfl (by decide) (by decide) cd
      (fun τ h => h.1.2.1.h45) (by omega) B.hLH
      (fun σ τ h hs hA => ⟨h.1.frame (by decide) (by decide) hs hA, fun j hj => by
        rw [hA 14 (by decide)]; exact h.2 j hj⟩) fun Z hZ σ h hx hprev => ?_
    obtain ⟨h, hcv⟩ := h
    have hZμ : Z ≤ 2 ^ μ := by omega
    have hCV : ∀ z < r₀ * ℓ₀, ∀ y < r₀ * ℓ₀, σ.A 14 (z * (r₀ * ℓ₀) + y) = cvM m ℓ₀ s Ad t z y := fun z hz y hy => by
      rw [hcv _ (by nlinarith), hF₁]
      simp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy, zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
    have hPOW : ∀ i ≤ r₀ * ℓ₀, σ.A 16 i = 2 ^ i := fun i hi => h.2.1.hPOW i (by omega)
    have hCVb : ∀ i < r₀ * ℓ₀ * (r₀ * ℓ₀), |σ.A 14 i| ≤ 2 ^ μ := fun i hi => by
      rw [hcv i hi]; exact (hcvb _ _).trans (by exact_mod_cast B.hBμ)
    have hHb : ∀ Z' < Z, |σ.A 15 Z'| ≤ 2 ^ μ := fun Z' hZ' => by
      rw [hprev Z' hZ']; exact wick_le_mu B.hBd1 B.hHμ _ hcvb Z'
    exact ⟨Ex.ok_of_sdW cn hμ1 (Ex.envB1 μ) B.hKμ (Sd_hEnt h.st B hZ hCVb hHb) (Ex.env1 hZμ) HO.hh,
      ev_hEnt hZ hPOW _ hCV hprev⟩
  -- the term
  have h3 : HT O L (fun σ => (TauP ℓ₀ r₀ m Q D a Ad s t σ ∧ ∀ j < r₀ * ℓ₀ * (r₀ * ℓ₀), σ.A 14 j = F₁ j) ∧
        ∀ Z < 2 ^ (r₀ * ℓ₀), σ.A 15 Z = F₂ Z) (asgP 61 76 (termE ℓ₀))
      (fun σ => (TauP ℓ₀ r₀ m Q D a Ad s t σ ∧ |termM m ℓ₀ s Ad D Q a t| ≤ 2 ^ (μ * (termE ℓ₀).W K)) ∧
        σ.s 61 = termM m ℓ₀ s Ad D Q a t) ((termE ℓ₀).cb K L + 80) := by
    obtain ⟨cg, cl, cd, cn⟩ := termE_chk ℓ₀
    refine asg_HT hO1 76 K 76 61 (termE ℓ₀) _ _ _ cg cl le_rfl cd (fun σ ⟨⟨h, _⟩, hH⟩ => ?_)
      (fun σ τ ⟨h, hb⟩ hs hA => ⟨h.frame (by decide) (show (14 : Fin 24) ≠ 7 ∧ _ by decide) hs
        (fun B _ => congrFun hA B), hb⟩)
    have hHb : ∀ Z < 2 ^ (r₀ * ℓ₀), |σ.A 15 Z| ≤ 2 ^ μ := fun Z hZ => by
      rw [hH Z hZ]; exact wick_le_mu B.hBd1 B.hHμ _ hcvb Z
    have hsd := Sd_termE h.st B hHb
    have hLs : tLs m ℓ₀ s t ≤ r₀ * ℓ₀ :=
      (tLs_le B.hm0 B.hℓ s t).trans (Nat.mul_le_mul_right _ h.2.2.2.2.1)
    have hev : (termE ℓ₀).ev [] σ = termM m ℓ₀ s Ad D Q a t :=
      ev_termE h.1.hm B.hm0 h.2.2.2.1 h.2.2.1 h.1.hQ h.1.hD B.hℓ
        (fun k hk => h.2.1.hTP k (by have := h.2.2.2.2.1; omega)) (h.2.1.hPOW _ (by omega)) a h.1.ha h.2.1.hB Ad
        (by rw [hH _ (lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
          (Nat.pow_le_pow_right (by norm_num) hLs)), hF₂]; exact (wkM_eq_wickC m ℓ₀ s Ad t hLs).symm)
    refine ⟨Ex.ok_of_sdW cn hμ1 (Ex.envB0 μ) B.hKμ hsd (Ex.envZ0 μ) HO.ht, hev, h, ?_⟩
    rw [← hev]; exact Ex.ev_le_W cn hμ1 (Ex.envB0 μ) B.hKμ hsd (Ex.envZ0 μ)
  exact HT.seq hO1 h1 (HT.seq hO1 h2 h3)

/-! ### The sum over tuples and the loop over `s` -/

theorem MomCtx.frame {m Q : ℕ} {D : ℤ} {a : ℕ → ℕ → ℕ} {Ad : ℕ → ℕ → ℤ} {σ τ : St 96 24}
    (h : MomCtx m Q D a Ad σ) {x : Fin 96} (hx : x ≠ 0 ∧ x ≠ 40 ∧ x ≠ 43)
    (hs : ∀ y : Fin 96, y.val < 76 → y ≠ x → τ.s y = σ.s y) (h7 : τ.A 7 = σ.A 7) (h9 : τ.A 9 = σ.A 9) :
    MomCtx m Q D a Ad τ :=
  h.of (hs 0 (by decide) (Ne.symm hx.1)) (hs 40 (by decide) (Ne.symm hx.2.1)) (hs 43 (by decide) (Ne.symm hx.2.2))
    h7 h9

theorem MomCtx.setS {m Q : ℕ} {D : ℤ} {a : ℕ → ℕ → ℕ} {Ad : ℕ → ℕ → ℤ} {σ : St 96 24}
    (h : MomCtx m Q D a Ad σ) {x : Fin 96} (hx : x ≠ 0 ∧ x ≠ 40 ∧ x ≠ 43) (v : ℤ) : MomCtx m Q D a Ad (setS σ x v) :=
  h.of (setS_s_ne _ (Ne.symm hx.1) _) (setS_s_ne _ (Ne.symm hx.2.1) _) (setS_s_ne _ (Ne.symm hx.2.2) _) rfl rfl

theorem MomTab.setS {ℓ₀ r₀ m : ℕ} {σ : St 96 24} (h : MomTab ℓ₀ r₀ m σ) {x : Fin 96} (hx : x ≠ 44 ∧ x ≠ 45)
    (v : ℤ) : MomTab ℓ₀ r₀ m (setS σ x v) :=
  h.of (setS_s_ne _ (Ne.symm hx.1) _) (setS_s_ne _ (Ne.symm hx.2) _) rfl rfl rfl

theorem tauB_wS (ℓ₀ r₀ : ℕ) {y : Fin 96} (hy : y.val < 76) (h1 : y ≠ 61) (h2 : y ≠ 62) (h3 : y ≠ 63) :
    (tauB ℓ₀ r₀).wS y = false := by
  simp only [tauB, HS.wS, tabP_wS (cvEnt_chk ℓ₀ r₀).2.2.1 hy (Ne.symm h2),
    tabP_wS (hEnt_chk r₀ ℓ₀).2.2.1 hy (Ne.symm h3), asgP_wS (termE_chk ℓ₀).2.2.1 hy (Ne.symm h1), Bool.or_false]

/-- The operation count of the sum over tuples. -/
def momSS (ℓ₀ r₀ m K L : ℕ) : ℕ := ((qg 17 (qv 56)).cb K L + 80) + (100 + tT m ℓ₀ ^ r₀ * (tauS ℓ₀ r₀ K L + 92))

/-- **The moment `s`**: the sum of the terms over the tuple indices. -/
theorem momS_HT {O : ℕ} (hO1 : 1 ≤ O) {ℓ₀ r₀ m Q : ℕ} {D : ℤ} {a : ℕ → ℕ → ℕ} {Ad : ℕ → ℕ → ℤ} {Bd L K μ : ℕ}
    (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) (HO : MomO ℓ₀ r₀ K μ O) {s : ℕ} (hs : s ≤ r₀) :
    HT O L (fun σ => (MomCtx m Q D a Ad σ ∧ MomTab ℓ₀ r₀ m σ) ∧ σ.s 56 = s) (momS ℓ₀ r₀)
      (fun σ => ((MomCtx m Q D a Ad σ ∧ MomTab ℓ₀ r₀ m σ) ∧ σ.s 56 = s) ∧ σ.s 59 = numMuM m ℓ₀ s Ad D Q a)
      (momSS ℓ₀ r₀ m K L) := by
  have hμ1 : 1 ≤ μ := by have := B.hPμ; omega
  have hμO := HO.hμ
  have hTs : tT m ℓ₀ ^ s ≤ 2 ^ μ := B.T_pow_le (by omega)
  have hTr : tT m ℓ₀ ^ s ≤ tT m ℓ₀ ^ r₀ := Nat.pow_le_pow_right B.T_pos hs
  set Inv : St 96 24 → Prop := fun σ => ((MomCtx m Q D a Ad σ ∧ MomTab ℓ₀ r₀ m σ) ∧ σ.s 56 = s) ∧
    σ.s 60 = ((tT m ℓ₀ ^ s : ℕ) : ℤ) with hInv
  -- the count `T^s`
  have h1 : HT O L (fun σ => (MomCtx m Q D a Ad σ ∧ MomTab ℓ₀ r₀ m σ) ∧ σ.s 56 = s) (asgP 60 76 (qg 17 (qv 56)))
      Inv ((qg 17 (qv 56)).cb K L + 80) := by
    refine asg_HT hO1 76 K 76 60 (qg 17 (qv 56)) _ _ _ rfl rfl le_rfl (by simp [qg, qv, Ex.dep])
      (fun σ ⟨⟨hc, ht⟩, h56⟩ => ?_) (fun σ τ ⟨⟨hc, ht⟩, h56⟩ hs' hA => ?_)
    · have hTP := ht.hTP s hs
      refine ⟨Ex.ok_of_sdW rfl hμ1 (Ex.envB0 μ) B.hKμ ?_ (Ex.envZ0 μ)
        (lt_of_le_of_lt (two_pow_mono (by simp [qg, qv, Ex.WA])) HO.hc), ?_, ⟨hc, ht⟩, h56⟩
      · simp only [Sd_qg, Sd_qv, ev_qv, h56, Int.toNat_natCast, hTP]
        exact ⟨leaf_nat (le_trans (by have := B.r_le; omega) B.c_le), by positivity,
          by exact_mod_cast (show s < L by have := B.r_le; have := B.hLr; omega), leaf_nat hTs⟩
      · simp only [ev_qg, ev_qv, h56, Int.toNat_natCast, hTP]
    · exact ⟨⟨hc.frame (by decide) hs' (by rw [hA]) (by rw [hA]),
        ht.of (hs' 44 (by decide) (by decide)) (hs' 45 (by decide) (by decide)) (by rw [hA]) (by rw [hA])
          (by rw [hA])⟩, (hs' 56 (by decide) (by decide)).trans h56⟩
  -- the sum
  have h2 := sumL_HT (L := L) hO1 59 57 60 61 (tauB ℓ₀ r₀) (tT m ℓ₀ ^ s) (tauS ℓ₀ r₀ K L)
    (fun t => termM m ℓ₀ s Ad D Q a t) (2 ^ (μ * (termE ℓ₀).W K)) Inv (by decide) (by decide) (by decide)
    (by decide) (fun σ h => h.2) (by omega) (by positivity)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hTs) (by positivity)) HO.hM)
    (tauB_wS ℓ₀ r₀ (by decide) (by decide) (by decide) (by decide))
    (tauB_wS ℓ₀ r₀ (by decide) (by decide) (by decide) (by decide))
    (fun σ v ⟨⟨⟨hc, ht⟩, h56⟩, h60⟩ => ⟨⟨⟨hc.setS (by decide) v, ht.setS (by decide) v⟩,
      by rw [setS_s_ne _ (by decide)]; exact h56⟩, by rw [setS_s_ne _ (by decide)]; exact h60⟩)
    (fun σ v ⟨⟨⟨hc, ht⟩, h56⟩, h60⟩ => ⟨⟨⟨hc.setS (by decide) v, ht.setS (by decide) v⟩,
      by rw [setS_s_ne _ (by decide)]; exact h56⟩, by rw [setS_s_ne _ (by decide)]; exact h60⟩)
    (fun t ht => ?_)
  · refine (HT.seq hO1 h1 (h2.post fun σ h => ⟨h.1.1, h.2⟩)).weaken ?_
    have := Nat.mul_le_mul_right (tauS ℓ₀ r₀ K L + 92) hTr
    unfold momSS; omega
  · have hb := (tauB_HT hO1 B HO s t).frame (R := fun σ => σ.s 60 = ((tT m ℓ₀ ^ s : ℕ) : ℤ))
      (fun σ h => (exec_s_frame 60 (tauB ℓ₀ r₀) σ (tauB_wS ℓ₀ r₀ (by decide) (by decide) (by decide)
        (by decide))).trans h)
    refine (hb.pre fun σ ⟨⟨⟨⟨hc, htab⟩, h56⟩, h60⟩, h57⟩ => ⟨⟨hc, htab, h56, h57, hs, ht⟩, h60⟩).post ?_
    rintro σ ⟨⟨⟨h, hb⟩, h61⟩, h60⟩
    exact ⟨⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h60⟩, h61, hb⟩

theorem setA_other {σ : St 96 24} {A B : Fin 24} (h : B ≠ A) (t : ℕ) (v : ℤ) : (setA σ A t v).A B = σ.A B := by
  funext u; rw [setA_A, if_neg (fun h' => h h'.1)]

theorem momS_wS (ℓ₀ r₀ : ℕ) {y : Fin 96} (hy : y.val < 76) (h0 : y ≠ 57) (h1 : y ≠ 59) (h2 : y ≠ 60) (h3 : y ≠ 61)
    (h4 : y ≠ 62) (h5 : y ≠ 63) : (momS ℓ₀ r₀).wS y = false := by
  have ha : (asgP 60 76 (qg 17 (qv 56))).wS y = false :=
    asgP_wS (e := qg 17 (qv 56)) (by simp [qg, qv, Ex.dep]) hy (Ne.symm h2)
  simp only [momS, foldL, HS.wS, ha, tauB_wS ℓ₀ r₀ hy h3 h4 h5, Bool.false_or, Bool.or_false,
    Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨Ne.symm h1, Ne.symm h0, Ne.symm h1⟩

theorem momS_wA (ℓ₀ r₀ : ℕ) : (momS ℓ₀ r₀).wA 13 = false := by
  simp only [momS, foldL, tauB, HS.wA, asgP_wA, tabP_wA (show (14 : Fin 24) ≠ 13 by decide),
    tabP_wA (show (15 : Fin 24) ≠ 13 by decide), Bool.or_false]

/-- The operation count of the moments loop. -/
def momLS (ℓ₀ r₀ m K L : ℕ) : ℕ := 160 + (20 + (r₀ + 1) * (momSS ℓ₀ r₀ m K L + 160 + 12 * L + 12))

/-- **The moments**: `numMuM s` into array `13` for `s ≤ r₀`. -/
theorem momLoop_HT {O : ℕ} (hO1 : 1 ≤ O) {ℓ₀ r₀ m Q : ℕ} {D : ℤ} {a : ℕ → ℕ → ℕ} {Ad : ℕ → ℕ → ℤ}
    {Bd L K μ : ℕ} (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) (HO : MomO ℓ₀ r₀ K μ O) :
    HT O L (fun σ => MomCtx m Q D a Ad σ ∧ MomTab ℓ₀ r₀ m σ) (momLoop ℓ₀ r₀)
      (fun σ => (MomCtx m Q D a Ad σ ∧ MomTab ℓ₀ r₀ m σ) ∧ ∀ s < r₀ + 1, σ.A 13 s = numMuM m ℓ₀ s Ad D Q a)
      (momLS ℓ₀ r₀ m K L) := by
  have hμ1 : 1 ≤ μ := by have := B.hPμ; omega
  have hμO := HO.hμ
  have hr1 : r₀ + 1 ≤ 2 ^ μ := le_trans (by have := B.r_le; omega) B.c_le
  set Inv : St 96 24 → Prop := fun σ => (MomCtx m Q D a Ad σ ∧ MomTab ℓ₀ r₀ m σ) ∧
    σ.s 46 = ((r₀ + 1 : ℕ) : ℤ) with hInv
  have h1 : HT O L (fun σ => MomCtx m Q D a Ad σ ∧ MomTab ℓ₀ r₀ m σ) (asgP 46 76 (qc ((r₀ + 1 : ℕ) : ℤ))) Inv
      ((qc ((r₀ + 1 : ℕ) : ℤ)).cb K L + 80) := by
    refine asg_HT hO1 76 K 76 46 (qc ((r₀ + 1 : ℕ) : ℤ)) _ _ _ rfl rfl le_rfl (by simp [qc, Ex.dep])
      (fun σ h => ⟨Ex.ok_of_sdW rfl hμ1 (Ex.envB0 μ) B.hKμ (leaf_nat hr1) (Ex.envZ0 μ)
        (lt_of_le_of_lt (two_pow_mono (by simp [qc, Ex.WA]; omega)) HO.hc), rfl, h⟩)
      (fun σ τ ⟨hc, ht⟩ hs hA => ⟨hc.frame (by decide) hs (by rw [hA]) (by rw [hA]),
        ht.of (hs 44 (by decide) (by decide)) (hs 45 (by decide) (by decide)) (by rw [hA]) (by rw [hA])
          (by rw [hA])⟩)
  have h2 := tabI_HT' (L := L) hO1 56 46 59 56 13 (momS ℓ₀ r₀) (r₀ + 1) (momSS ℓ₀ r₀ m K L)
    (fun s => numMuM m ℓ₀ s Ad D Q a) id Inv (by decide) (fun σ h => h.2) (by omega)
    (fun j hj => ⟨by have := B.r_le; have := B.hLr; simp; omega, by simp; omega⟩) (fun i _ j _ h => h)
    (momS_wS ℓ₀ r₀ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (momS_wA ℓ₀ r₀)
    (fun σ v ⟨⟨hc, ht⟩, h46⟩ => ⟨⟨hc.setS (by decide) v, ht.setS (by decide) v⟩,
      by rw [setS_s_ne _ (by decide)]; exact h46⟩)
    (fun σ j v _ ⟨⟨hc, ht⟩, h46⟩ => ⟨⟨hc.of rfl rfl rfl (setA_other (by decide) _ _) (setA_other (by decide) _ _),
      ht.of rfl rfl (setA_other (by decide) _ _) (setA_other (by decide) _ _) (setA_other (by decide) _ _)⟩, h46⟩)
    (fun j hj => ?_)
  · exact (HT.seq hO1 h1 (h2.post fun σ h => ⟨h.1.1, h.2⟩)).weaken (by unfold momLS; simp [qc, Ex.cb])
  · have hb := (momS_HT hO1 B HO (s := j) (by omega)).frame (R := fun σ => σ.s 46 = ((r₀ + 1 : ℕ) : ℤ))
      (fun σ h => (exec_s_frame 46 (momS ℓ₀ r₀) σ (momS_wS ℓ₀ r₀ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide))).trans h)
    refine (hb.pre fun σ ⟨⟨h, h46⟩, h56⟩ => ⟨⟨h, h56⟩, h46⟩).post ?_
    rintro σ ⟨⟨⟨h, h56⟩, h59⟩, h46⟩
    exact ⟨⟨h, h46⟩, h59, h56⟩

/-! ### The tables -/

/-- The state of the preamble after `k` tables. -/
structure PreS (ℓ₀ r₀ m Q : ℕ) (D : ℤ) (a : ℕ → ℕ → ℕ) (Ad : ℕ → ℕ → ℤ) (k : ℕ) (σ : St 96 24) : Prop where
  ctx : MomCtx m Q D a Ad σ
  h44 : σ.s 44 = ((r₀ * ℓ₀ * (r₀ * ℓ₀) : ℕ) : ℤ)
  h45 : σ.s 45 = ((2 ^ (r₀ * ℓ₀) : ℕ) : ℤ)
  pw : 1 ≤ k → ∀ i < r₀ * ℓ₀ + 2, σ.A 16 i = 2 ^ i
  tp : 2 ≤ k → ∀ j < r₀ + 1, σ.A 17 j = ((tT m ℓ₀ ^ j : ℕ) : ℤ)
  bp : 3 ≤ k → ∀ idx < ℓ₀ * (ℓ₀ + 3), σ.A 18 idx = bpc (idx / (ℓ₀ + 3)) (idx % (ℓ₀ + 3))

theorem PreS.frame {ℓ₀ r₀ m Q : ℕ} {D : ℤ} {a : ℕ → ℕ → ℕ} {Ad : ℕ → ℕ → ℤ} {k : ℕ} {σ τ : St 96 24}
    (h : PreS ℓ₀ r₀ m Q D a Ad k σ) {x : Fin 96} {Aw : Fin 24}
    (hx : x ≠ 0 ∧ x ≠ 40 ∧ x ≠ 43 ∧ x ≠ 44 ∧ x ≠ 45)
    (hAw : Aw ≠ 7 ∧ Aw ≠ 9 ∧ (1 ≤ k → Aw ≠ 16) ∧ (2 ≤ k → Aw ≠ 17) ∧ (3 ≤ k → Aw ≠ 18))
    (hs : ∀ y : Fin 96, y.val < 76 → y ≠ x → τ.s y = σ.s y) (hA : ∀ B, B ≠ Aw → τ.A B = σ.A B) :
    PreS ℓ₀ r₀ m Q D a Ad k τ where
  ctx := h.ctx.frame ⟨hx.1, hx.2.1, hx.2.2.1⟩ hs (hA 7 (Ne.symm hAw.1)) (hA 9 (Ne.symm hAw.2.1))
  h44 := (hs 44 (by decide) (Ne.symm hx.2.2.2.1)).trans h.h44
  h45 := (hs 45 (by decide) (Ne.symm hx.2.2.2.2)).trans h.h45
  pw hk i hi := by rw [hA 16 (Ne.symm (hAw.2.2.1 hk))]; exact h.pw hk i hi
  tp hk j hj := by rw [hA 17 (Ne.symm (hAw.2.2.2.1 hk))]; exact h.tp hk j hj
  bp hk i hi := by rw [hA 18 (Ne.symm (hAw.2.2.2.2 hk))]; exact h.bp hk i hi

theorem PreS.tab {ℓ₀ r₀ m Q : ℕ} {D : ℤ} {a : ℕ → ℕ → ℕ} {Ad : ℕ → ℕ → ℤ} {σ : St 96 24}
    (h : PreS ℓ₀ r₀ m Q D a Ad 3 σ) (hℓ : 3 ≤ ℓ₀) : MomCtx m Q D a Ad σ ∧ MomTab ℓ₀ r₀ m σ := by
  have hW0 : 0 < ℓ₀ + 3 := by omega
  refine ⟨h.ctx, fun k hk => h.tp (by omega) k (by omega), fun i hi => h.pw (by omega) i (by omega),
    fun n hn t ht => ?_, h.h44, h.h45⟩
  rw [h.bp le_rfl _ (by nlinarith), Nat.add_comm, Nat.add_mul_div_right _ _ hW0, Nat.div_eq_of_lt ht, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

/-- A constant into a variable. -/
theorem asgC_HT {O : ℕ} (hO1 : 1 ≤ O) {L K μ : ℕ} (hμ1 : 1 ≤ μ) (hKμ : K ≤ 2 ^ μ) (hc : (2 : ℤ) ^ (μ * 2) < O)
    (x : Fin 96) (z : ℕ) (hz : z ≤ 2 ^ μ) (P R : St 96 24 → Prop) (hPR : ∀ σ, P σ → R σ)
    (hR : ∀ σ τ, R σ → (∀ y : Fin 96, y.val < 76 → y ≠ x → τ.s y = σ.s y) → τ.A = σ.A → R τ) :
    HT O L P (asgP x 76 (qc (z : ℤ))) (fun τ => R τ ∧ τ.s x = z) ((qc (z : ℤ)).cb K L + 80) :=
  asg_HT hO1 76 K 76 x (qc (z : ℤ)) P R z rfl rfl le_rfl (by simp [qc, Ex.dep])
    (fun σ h => ⟨Ex.ok_of_sdW rfl hμ1 (Ex.envB0 μ) hKμ (leaf_nat hz) (Ex.envZ0 μ)
      (lt_of_le_of_lt (two_pow_mono (by simp [qc, Ex.WA]; omega)) hc), rfl, hPR σ h⟩) hR

/-- The operation count of the preamble. -/
def momPreS (ℓ₀ r₀ K L : ℕ) : ℕ :=
  6 * (80 + 80) + (20 + (r₀ * ℓ₀ + 2) * (powEnt.cb K L + 160 + 12 * L + 12)) +
    (20 + (r₀ + 1) * ((tpEnt ℓ₀).cb K L + 160 + 12 * L + 12)) +
    (20 + ℓ₀ * (ℓ₀ + 3) * ((bpcEnt ℓ₀).cb K L + 160 + 12 * L + 12))

/-- **The tables of the moments.** -/
theorem momPre_HT {O : ℕ} (hO1 : 1 ≤ O) {ℓ₀ r₀ m Q : ℕ} {D : ℤ} {a : ℕ → ℕ → ℕ} {Ad : ℕ → ℕ → ℤ}
    {Bd L K μ : ℕ} (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) (HO : MomO ℓ₀ r₀ K μ O) :
    HT O L (MomCtx m Q D a Ad) (momPre ℓ₀ r₀) (fun σ => MomCtx m Q D a Ad σ ∧ MomTab ℓ₀ r₀ m σ) (momPreS ℓ₀ r₀ K L) := by
  have hμ1 : 1 ≤ μ := by have := B.hPμ; omega
  have hμO := HO.hμ
  have hKp1 : 1 ≤ r₀ * ℓ₀ := by have := B.hr; have := B.hℓ; nlinarith
  have hKK : r₀ * ℓ₀ * (r₀ * ℓ₀) ≤ 2 ^ μ :=
    le_trans (Nat.mul_le_mul (by omega) (by omega)) (le_trans (le_of_eq (sq _).symm) B.hcμ)
  have h2K : 2 ^ (r₀ * ℓ₀) ≤ 2 ^ μ := Nat.pow_le_pow_right (by norm_num) (by have := B.hPμ; omega)
  have hcK : r₀ * ℓ₀ + ℓ₀ + 3 ≤ 2 ^ μ := B.c_le
  have hBB : ℓ₀ * (ℓ₀ + 3) ≤ 2 ^ μ :=
    le_trans (Nat.mul_le_mul (by have := B.l_le; omega) (by omega)) (le_trans (le_of_eq (sq _).symm) B.hcμ)
  have hr1 : r₀ + 1 ≤ 2 ^ μ := le_trans (by have := B.r_le; omega) hcK
  have ac := fun x z hz P R hPR hR => asgC_HT (L := L) hO1 hμ1 B.hKμ HO.hc x z hz P R hPR hR
  -- the counts
  have a1 := ac 44 _ hKK (MomCtx m Q D a Ad) (MomCtx m Q D a Ad) (fun _ h => h)
    (fun σ τ h hs hA => h.frame (by decide) hs (by rw [hA]) (by rw [hA]))
  have a2 := ac 45 _ h2K (fun σ => MomCtx m Q D a Ad σ ∧ σ.s 44 = ((r₀ * ℓ₀ * (r₀ * ℓ₀) : ℕ) : ℤ))
    (fun σ => MomCtx m Q D a Ad σ ∧ σ.s 44 = ((r₀ * ℓ₀ * (r₀ * ℓ₀) : ℕ) : ℤ)) (fun _ h => h)
    (fun σ τ h hs hA => ⟨h.1.frame (by decide) hs (by rw [hA]) (by rw [hA]), (hs 44 (by decide) (by decide)).trans h.2⟩)
  have toPre : ∀ σ, (MomCtx m Q D a Ad σ ∧ σ.s 44 = ((r₀ * ℓ₀ * (r₀ * ℓ₀) : ℕ) : ℤ)) ∧
      σ.s 45 = ((2 ^ (r₀ * ℓ₀) : ℕ) : ℤ) → PreS ℓ₀ r₀ m Q D a Ad 0 σ := fun σ h =>
    ⟨h.1.1, h.1.2, h.2, fun h => absurd h (by omega), fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
  -- three tables, each after setting its count
  have a3 := ac 46 (r₀ * ℓ₀ + 2) (by omega) (PreS ℓ₀ r₀ m Q D a Ad 0) (PreS ℓ₀ r₀ m Q D a Ad 0) (fun _ h => h)
    (fun σ τ h hs hA => h.frame (Aw := 13) (by decide) (by decide) hs (fun B _ => congrFun hA B))
  have t1 : HT O L (fun σ => PreS ℓ₀ r₀ m Q D a Ad 0 σ ∧ σ.s 46 = ((r₀ * ℓ₀ + 2 : ℕ) : ℤ)) (tabP 47 46 16 76 powEnt)
      (fun σ => (PreS ℓ₀ r₀ m Q D a Ad 0 σ ∧ σ.s 46 = ((r₀ * ℓ₀ + 2 : ℕ) : ℤ)) ∧ ∀ j < r₀ * ℓ₀ + 2, σ.A 16 j = 2 ^ j)
      (20 + (r₀ * ℓ₀ + 2) * (powEnt.cb K L + 160 + 12 * L + 12)) := by
    obtain ⟨cg, cl, cd, cn, -⟩ := tabs_chk ℓ₀
    refine tab_HT hO1 76 K 76 47 46 16 powEnt _ (fun j => 2 ^ j) _ cg cl le_rfl (by decide) (by decide) cd
      (fun τ h => h.2) (by omega) (by have := B.hLr; omega)
      (fun σ τ h hs hA => ⟨h.1.frame (by decide) (by decide) hs hA, (hs 46 (by decide) (by decide)).trans h.2⟩)
      fun j hj σ h hx _ => ⟨Ex.ok_of_sdW cn hμ1 (Ex.envB1 μ) B.hKμ (Sd_powEnt B (by omega)) (Ex.env1 (by omega))
        HO.hpw, ev_powEnt j⟩
  have a4 := ac 46 (r₀ + 1) hr1 (fun σ => (PreS ℓ₀ r₀ m Q D a Ad 0 σ ∧ σ.s 46 = ((r₀ * ℓ₀ + 2 : ℕ) : ℤ)) ∧
      ∀ j < r₀ * ℓ₀ + 2, σ.A 16 j = 2 ^ j) (PreS ℓ₀ r₀ m Q D a Ad 1)
    (fun σ ⟨⟨h, _⟩, hp⟩ => ⟨h.ctx, h.h44, h.h45, fun _ => hp, fun h => absurd h (by omega),
      fun h => absurd h (by omega)⟩)
    (fun σ τ h hs hA => h.frame (Aw := 13) (by decide) (by decide) hs (fun B _ => congrFun hA B))
  have t2 : HT O L (fun σ => PreS ℓ₀ r₀ m Q D a Ad 1 σ ∧ σ.s 46 = ((r₀ + 1 : ℕ) : ℤ)) (tabP 47 46 17 76 (tpEnt ℓ₀))
      (fun σ => (PreS ℓ₀ r₀ m Q D a Ad 1 σ ∧ σ.s 46 = ((r₀ + 1 : ℕ) : ℤ)) ∧
        ∀ j < r₀ + 1, σ.A 17 j = ((tT m ℓ₀ ^ j : ℕ) : ℤ))
      (20 + (r₀ + 1) * ((tpEnt ℓ₀).cb K L + 160 + 12 * L + 12)) := by
    obtain ⟨-, -, -, -, cg, cl, cd, cn, -⟩ := tabs_chk ℓ₀
    refine tab_HT hO1 76 K 76 47 46 17 (tpEnt ℓ₀) _ (fun j => ((tT m ℓ₀ ^ j : ℕ) : ℤ)) _ cg cl le_rfl (by decide)
      (by decide) cd (fun τ h => h.2) (by omega) (by have := B.r_le; have := B.hLr; omega)
      (fun σ τ h hs hA => ⟨h.1.frame (by decide) (by decide) hs hA, (hs 46 (by decide) (by decide)).trans h.2⟩)
      fun j hj σ h hx _ => ⟨Ex.ok_of_sdW cn hμ1 (Ex.envB1 μ) B.hKμ (Sd_tpEnt h.1.ctx.hm B (by omega))
        (Ex.env1 (by omega)) HO.htp, ev_tpEnt h.1.ctx.hm j⟩
  have a5 := ac 46 (ℓ₀ * (ℓ₀ + 3)) hBB (fun σ => (PreS ℓ₀ r₀ m Q D a Ad 1 σ ∧ σ.s 46 = ((r₀ + 1 : ℕ) : ℤ)) ∧
      ∀ j < r₀ + 1, σ.A 17 j = ((tT m ℓ₀ ^ j : ℕ) : ℤ)) (PreS ℓ₀ r₀ m Q D a Ad 2)
    (fun σ ⟨⟨h, _⟩, hp⟩ => ⟨h.ctx, h.h44, h.h45, fun _ => h.pw le_rfl, fun _ => hp, fun h => absurd h (by omega)⟩)
    (fun σ τ h hs hA => h.frame (Aw := 13) (by decide) (by decide) hs (fun B _ => congrFun hA B))
  have t3 : HT O L (fun σ => PreS ℓ₀ r₀ m Q D a Ad 2 σ ∧ σ.s 46 = ((ℓ₀ * (ℓ₀ + 3) : ℕ) : ℤ))
      (tabP 47 46 18 76 (bpcEnt ℓ₀))
      (fun σ => (PreS ℓ₀ r₀ m Q D a Ad 2 σ ∧ σ.s 46 = ((ℓ₀ * (ℓ₀ + 3) : ℕ) : ℤ)) ∧
        ∀ j < ℓ₀ * (ℓ₀ + 3), σ.A 18 j = bpc (j / (ℓ₀ + 3)) (j % (ℓ₀ + 3)))
      (20 + ℓ₀ * (ℓ₀ + 3) * ((bpcEnt ℓ₀).cb K L + 160 + 12 * L + 12)) := by
    obtain ⟨-, -, -, -, -, -, -, -, cg, cl, cd, cn⟩ := tabs_chk ℓ₀
    refine tab_HT hO1 76 K 76 47 46 18 (bpcEnt ℓ₀) _ (fun j => bpc (j / (ℓ₀ + 3)) (j % (ℓ₀ + 3))) _ cg cl le_rfl
      (by decide) (by decide) cd (fun τ h => h.2) (by omega) B.hLB
      (fun σ τ h hs hA => ⟨h.1.frame (by decide) (by decide) hs hA, (hs 46 (by decide) (by decide)).trans h.2⟩)
      fun j hj σ h hx hprev => ⟨Ex.ok_of_sdW cn hμ1 (Ex.envB1 μ) B.hKμ (Sd_bpcEnt B hj hprev)
        (Ex.env1 (by omega)) HO.hbp, ev_bpcEnt j hprev⟩
  have hfin := HT.seq hO1 a1 (HT.seq hO1 a2 (HT.seq hO1 (a3.pre fun σ h => toPre σ h) (HT.seq hO1 t1
    (HT.seq hO1 a4 (HT.seq hO1 t2 (HT.seq hO1 a5 t3))))))
  refine (hfin.post fun σ ⟨⟨h, _⟩, hb⟩ => (PreS.tab ⟨h.ctx, h.h44, h.h45, fun _ => h.pw (by omega),
    fun _ => h.tp le_rfl, fun _ => hb⟩ B.hℓ)).weaken ?_
  simp only [momPreS, qc, Ex.cb]; omega

/-- **The moments program**: from the inputs, the moments `numMuM s` for `s ≤ r₀` into array `13`. -/
theorem momP_HT {O : ℕ} (hO1 : 1 ≤ O) {ℓ₀ r₀ m Q : ℕ} {D : ℤ} {a : ℕ → ℕ → ℕ} {Ad : ℕ → ℕ → ℤ}
    {Bd L K μ : ℕ} (B : MomB ℓ₀ r₀ m Q D a Ad Bd L K μ) (HO : MomO ℓ₀ r₀ K μ O) :
    HT O L (MomCtx m Q D a Ad) (momP ℓ₀ r₀)
      (fun σ => (MomCtx m Q D a Ad σ ∧ MomTab ℓ₀ r₀ m σ) ∧ ∀ s < r₀ + 1, σ.A 13 s = numMuM m ℓ₀ s Ad D Q a)
      (momPreS ℓ₀ r₀ K L + momLS ℓ₀ r₀ m K L) :=
  HT.seq hO1 (momPre_HT hO1 B HO) (momLoop_HT hO1 B HO)

end HL

end RM

end RegularSampling
