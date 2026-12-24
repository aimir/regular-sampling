/-
  M5, layer M for N-level programs: the coin machine of a program over `k + 1` natural-number variables. The input
  phase leaves `[inItem x]`; a straight-line VM preparation pushes `k` zero variables below it, giving the valuation
  `nInit k (bitsVal x)` (variable 0 holds the input number). After the program, the output phase reads variable 0 as
  the output bits.
-/
import RegularSampling.Machine.RM.NCode
import RegularSampling.Machine.RM.Assemble

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-- The initial valuation: variable 0 holds `N`, the others `0`. -/
def nInit (k N : ℕ) : Val (k + 1) := fun i => if i = 0 then N else 0

/-- Preparation: push `k` empty items, then bring the input item back on top. -/
def prepL (k : ℕ) : List Ins := List.replicate k (.push []) ++ [.roll k]

theorem runL_replicate_push (k : ℕ) (vs : VS) : runL (List.replicate k (.push [])) vs = List.replicate k [] ++ vs := by
  induction k generalizing vs with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', runL_append, ih]
    simp only [runL_cons, runL_nil, Ins.sem]
    rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc, List.singleton_append]

theorem runL_prep (k : ℕ) (x : List Bool) : runL (prepL k) [x] = x :: List.replicate k [] := by
  rw [prepL, runL_append, runL_replicate_push]
  simp only [runL_cons, runL_nil, Ins.sem]
  have := rollV_split (List.replicate k []) x []
  simpa using this

theorem encN_nInit (k N : ℕ) : encN (nInit k N) = Nat.bits N :: List.replicate k [] := by
  simp only [encN, List.ofFn_succ, nInit, if_true]
  congr 1
  apply List.ext_getElem
  · simp
  · intro n h₁ h₂
    simp [Fin.succ_ne_zero]

/-- The preparation's cost bound, in the input length. -/
def Kprep (k X : ℕ) : ℕ := (k + 3) * W (spB (prepL k) * (X + 3))

/-- The program around an N-level program `B`: input phase, preparation, `B`, output phase. -/
def wrapN {k : ℕ} (B : NCode (k + 1)) : Code 8 := .seq initC (.seq (progL (prepL k)).code (.seq B.code finC))

/-- The output of a valuation: variable 0, read as a row-major `n × n` adjacency matrix. -/
def outN (n : ℕ) {k : ℕ} (ν : Val (k + 1)) : Fin n → Fin n → Bool := outOf n [Nat.bits (ν 0)]

theorem inItem_eq (x : List Bool) : inItem x = Nat.bits (bitsVal x) := rfl

/-- The preparation lands in the initial valuation's state. -/
theorem prep_lands (k : ℕ) (x : List Bool) (c : List (Col 8)) (hc : VInvC c ∧ VAbs c = [inItem x]) :
    Lands ((progL (prepL k)).code.den c) (fun y => NInv (k + 1) y ∧ NAbs (k + 1) y = nInit k (bitsVal x)) ∧
      ((progL (prepL k)).code.den c).cost 1 ≤ Kprep k x.length := by
  obtain ⟨l, co⟩ := (progL_det (prepL k)).lands hc.1
  rw [hc.2, runL_prep, inItem_eq, ← encN_nInit] at l
  refine ⟨l.mono fun y ⟨hy, hy'⟩ => ⟨⟨hy, by rw [NCanon, hy', decN_encN]⟩, by rw [NAbs, hy', decN_encN]⟩,
    co.trans ?_⟩
  rw [hc.2]
  have hl : (prepL k).length = k + 1 := by simp [prepL]
  have hv : vsize [inItem x] ≤ x.length + 1 := by
    rw [vsize_cons, vsize_nil, inItem_eq]; have := length_bits_le x; omega
  have : ((prepL k).length + 2) * W (spL (prepL k) [inItem x]) ≤ Kprep k x.length := by
    rw [hl, Kprep]
    refine Nat.mul_le_mul le_rfl (W_mono ((spL_le _ _).trans (Nat.mul_le_mul_left _ (by omega))))
  exact_mod_cast this

/-- **The law of the whole program** for an N-level program. -/
theorem wrapN_law {k : ℕ} (B : NCode (k + 1)) (x : List Bool) (n : ℕ) (G : (Fin n → Fin n → Bool) → ℝ≥0∞) :
    ∑' y, ((wrapN B).den (x.map rawCol)).dist y * G (outAdj n (true :: y.map (· 2))) =
      ∑' ν, (B.aden (nInit k (bitsVal x))).dist ν * G (outN n ν) := by
  rw [wrapN, Code.tsum_den_seq]
  refine (initC_spec x).1.tsum_eq fun c₁ hc₁ => ?_
  rw [Code.tsum_den_seq]
  refine (prep_lands k x c₁ hc₁).1.tsum_eq fun c₂ ⟨hc₂, hv₂⟩ => ?_
  rw [Code.tsum_den_seq]
  obtain ⟨hl, hs, -⟩ := ACode.refine B c₂ hc₂
  rw [← hv₂, ← hl (fun ν => G (outN n ν))]
  refine tsum_congr_supp _ _ _ fun c₃ hc₃ => ?_
  obtain ⟨hI, hC⟩ := hs c₃ hc₃
  refine (finC_spec c₃ hI).1.tsum_eq fun w hw => ?_
  rw [outAdj_eq n w _ hw.1]
  have e : (VAbs c₃).headD [] = Nat.bits (decN (k + 1) (VAbs c₃) 0) := by
    conv_lhs => rw [hC]
    simp [encN, List.ofFn_succ]
  rw [e]; rfl

/-- **The cost of the whole program** for an N-level program, with the width of the final columns. -/
theorem wrapN_cost {k : ℕ} (B : NCode (k + 1)) (x : List Bool) (Vf : ℕ)
    (hV : ∀ ν, (B.aden (nInit k (bitsVal x))).dist ν ≠ 0 → nsz ν ≤ Vf) :
    ((wrapN B).den (x.map rawCol)).cost 1 + ∑' y, ((wrapN B).den (x.map rawCol)).dist y * (y.length + 1 : ℝ≥0∞) ≤
      Kin x.length + Kprep k x.length + (B.aden (nInit k (bitsVal x))).cost 0 + (Kfin Vf + Lfin Vf + 1 : ℕ) := by
  obtain ⟨li, ci⟩ := initC_spec x
  have hmid : ∀ c₂, NInv (k + 1) c₂ ∧ NAbs (k + 1) c₂ = nInit k (bitsVal x) →
      ((Code.seq B.code finC).den c₂).cost 1 ≤ (B.aden (nInit k (bitsVal x))).cost 0 + Kfin Vf ∧
      ∑' y, ((Code.seq B.code finC).den c₂).dist y * (y.length + 1 : ℝ≥0∞) ≤ (Lfin Vf + 1 : ℕ) := by
    rintro c₂ ⟨hc₂, hv₂⟩
    obtain ⟨hl, hs, hc⟩ := ACode.refine B c₂ hc₂
    rw [hv₂] at hl hc
    have hsupp : ∀ c₃, (B.code.den c₂).dist c₃ ≠ 0 → vsize (VAbs c₃) ≤ Vf := by
      intro c₃ hc₃
      have h1 := supp_of_law_gen (B.code.den c₂) (NAbs (k + 1)) _ hl (fun ν => nsz ν ≤ Vf) hV c₃ hc₃
      have h2 := (hs c₃ hc₃).2
      unfold nsz NAbs at h1
      rw [h2]; exact h1
    constructor
    · rw [Code.cost_den_seq]
      refine add_le_add hc ?_
      refine tsum_le_of_supp _ fun c₃ hc₃ => ((finC_spec c₃ (hs c₃ hc₃).1).2.trans ?_)
      exact_mod_cast Kfin_mono (hsupp c₃ hc₃)
    · rw [Code.tsum_den_seq]
      refine tsum_le_of_supp _ fun c₃ hc₃ => tsum_le_of_supp _ fun w hw => ?_
      have := ((finC_spec c₃ (hs c₃ hc₃).1).1.1 w hw).2.trans (Lfin_mono (hsupp c₃ hc₃))
      exact_mod_cast Nat.add_le_add_right this 1
  rw [wrapN, Code.cost_den_seq, Code.tsum_den_seq]
  have e1 : ∑' c₁, (initC.den (x.map rawCol)).dist c₁ *
      ((Code.seq (progL (prepL k)).code (.seq B.code finC)).den c₁).cost 1 ≤
      (Kprep k x.length : ℝ≥0∞) + ((B.aden (nInit k (bitsVal x))).cost 0 + Kfin Vf) := by
    refine tsum_le_of_supp _ fun c₁ h => ?_
    obtain ⟨lp, cp⟩ := prep_lands k x c₁ (li.1 c₁ h)
    exact cost_seq_le lp cp fun c₂ hc₂ => (hmid c₂ hc₂).1
  have e2 : ∑' c₁, (initC.den (x.map rawCol)).dist c₁ *
      ∑' y, ((Code.seq (progL (prepL k)).code (.seq B.code finC)).den c₁).dist y * (y.length + 1 : ℝ≥0∞) ≤
      (Lfin Vf + 1 : ℕ) := by
    refine tsum_le_of_supp _ fun c₁ h => ?_
    obtain ⟨lp, -⟩ := prep_lands k x c₁ (li.1 c₁ h)
    rw [Code.tsum_den_seq]
    exact tsum_le_of_supp _ fun c₂ hc₂ => (hmid c₂ (lp.1 c₂ hc₂)).2
  calc _ ≤ ((Kin x.length : ℕ) : ℝ≥0∞) + ((Kprep k x.length : ℝ≥0∞) + ((B.aden (nInit k (bitsVal x))).cost 0 +
        Kfin Vf)) + (Lfin Vf + 1 : ℕ) := add_le_add (add_le_add ci e1) e2
    _ = _ := by push_cast; ring

/-- **An N-level program gives a coin machine** (as `vm_machine`). -/
theorem vm_machineN {k : ℕ} (B : NCode (k + 1)) : ∃ (M : CoinMachine) (T : Polynomial ℕ) (κ : ℕ),
    Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength M.step encBits encBits
      (fun ℓ => T.eval ℓ) (fun ℓ => (0 : Polynomial ℕ).eval ℓ) ∧
    ∀ (x : Bits) (n : ℕ) (P : Rand (Fin n → Fin n → Bool)) (K : ℝ≥0∞) (e Vf : ℕ),
      (∀ b, marker (b :: false :: x) = false) →
      Sim (B.aden (nInit k (bitsVal x))) (outN n) P K e →
      (∀ ν, (B.aden (nInit k (bitsVal x))).dist ν ≠ 0 → nsz ν ≤ Vf) →
      Realizes M x n P (fun ℓ => T.eval (ℓ + 1) + 1) e
        (κ * (((x.length + 1 + Kin x.length + Kprep k x.length + Kfin Vf + Lfin Vf + 1 : ℕ) : ℝ≥0∞) + K)) := by
  classical
  obtain ⟨T, κ, hT, h⟩ := code_machine (wrapN B) 2 (Nat.lt_two_pow_self (n := (wrapN B).size))
  refine ⟨((wrapN B).compile 2 (wrapN B).size).machine, T, κ, hT, fun x n P K e Vf hx hsim hV => ?_⟩
  obtain ⟨hout, hcost⟩ := h x hx
  refine ⟨fun A => ?_, ?_⟩
  · rw [hout n A, wrapN_law B x n (fun C => if C = A then 1 else 0), hsim.1 (fun C => if C = A then 1 else 0),
      tsum_eq_single A (fun b hb => by simp [hb])]
    simp
  · refine hcost.trans ?_
    have hw := wrapN_cost B x Vf hV
    have hs := hsim.2
    set Q : ℕ := x.length + 1 + Kin x.length + Kprep k x.length + Kfin Vf + Lfin Vf + 1
    set C := P.cost e + 1
    have hC : (1 : ℝ≥0∞) ≤ C := le_add_self
    calc (κ : ℝ≥0∞) * ((x.length + 1 : ℝ≥0∞) + ((wrapN B).den (x.map rawCol)).cost 1 +
          ∑' y, ((wrapN B).den (x.map rawCol)).dist y * (y.length + 1 : ℝ≥0∞))
        = κ * ((x.length + 1 : ℝ≥0∞) + (((wrapN B).den (x.map rawCol)).cost 1 +
          ∑' y, ((wrapN B).den (x.map rawCol)).dist y * (y.length + 1 : ℝ≥0∞))) := by rw [add_assoc]
      _ ≤ κ * ((x.length + 1 : ℝ≥0∞) + ((Kin x.length : ℕ) + (Kprep k x.length : ℕ) + K * C +
          (Kfin Vf + Lfin Vf + 1 : ℕ))) := by
          have h2 : ((wrapN B).den (x.map rawCol)).cost 1 +
              ∑' y, ((wrapN B).den (x.map rawCol)).dist y * (y.length + 1 : ℝ≥0∞) ≤
              (Kin x.length : ℕ) + (Kprep k x.length : ℕ) + K * C + (Kfin Vf + Lfin Vf + 1 : ℕ) :=
            hw.trans (by gcongr)
          gcongr
      _ = κ * ((Q : ℝ≥0∞) + K * C) := by simp only [Q]; push_cast; ring
      _ ≤ κ * ((Q : ℝ≥0∞) * C + K * C) := by gcongr; exact le_mul_of_one_le_right (by simp) hC
      _ = κ * ((Q : ℝ≥0∞) + K) * C := by ring

end

end RM

end RegularSampling
