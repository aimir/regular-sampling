/-
  M5, layer LN: rational Bernoulli coins. Library routines on `k + 16` variables use the scratch registers
  `1, …, 15` (`sc k i`) and variable 0 (counters and loop flags); the caller's data lives in variables `≥ 16`.

  `bernLoop` implements `Rand.bernoulli q`: registers 6, 7, 8 hold `num q`, `den q` and `log₂ (den q) + 1`; the
  result bit is left in register 5.
-/
import RegularSampling.Machine.RM.NLib

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

/-- Scratch register `i < 16` of a valuation of `k + 16` variables. -/
def sc (k i : ℕ) (h : i < 16 := by decide) : Fin (k + 16) := ⟨i, by omega⟩

@[simp] theorem sc_inj {k i j : ℕ} {hi : i < 16} {hj : j < 16} : sc k i hi = sc k j hj ↔ i = j := by
  simp [sc, Fin.ext_iff]

@[simp] theorem sc_eq_zero {k i : ℕ} {hi : i < 16} : sc k i hi = 0 ↔ i = 0 := by
  simp [sc, Fin.ext_iff]

@[simp] theorem zero_eq_sc {k i : ℕ} {hi : i < 16} : (0 : Fin (k + 16)) = sc k i hi ↔ i = 0 := by
  rw [eq_comm]; exact sc_eq_zero

/-- A variable is a low scratch register `0, …, 8` or none of them. -/
theorem fin_cases9 {k : ℕ} (i : Fin (k + 16)) :
    i = 0 ∨ i = sc k 1 ∨ i = sc k 2 ∨ i = sc k 3 ∨ i = sc k 4 ∨ i = sc k 5 ∨ i = sc k 6 ∨ i = sc k 7 ∨ i = sc k 8 ∨
      (i ≠ 0 ∧ i ≠ sc k 1 ∧ i ≠ sc k 2 ∧ i ≠ sc k 3 ∧ i ≠ sc k 4 ∧ i ≠ sc k 5 ∧ i ≠ sc k 6 ∧ i ≠ sc k 7 ∧
        i ≠ sc k 8) := by
  rcases i with ⟨v, hv⟩
  simp only [sc, Fin.ext_iff, Fin.val_zero, ne_eq]
  omega

section Bern

variable {k : ℕ}

/-- The preparation of a round: counter := L, acc := 0, power := 1. -/
def bernPre : NCode (k + 16) := .seq (N.copy 0 (sc k 8)) (.seq (N.set (sc k 1) 0) (N.set (sc k 2) 1))

/-- The end of a round: result := [u < num], flag := 1 − [u < den], then clear the temporaries. -/
def bernPost : NCode (k + 16) :=
  .seq (N.lt (sc k 5) (sc k 1) (sc k 6)) (.seq (N.lt (sc k 3) (sc k 1) (sc k 7))
    (.seq (N.sub 0 (sc k 4) (sc k 3)) (.seq (N.set (sc k 1) 0) (.seq (N.set (sc k 2) 0) (N.set (sc k 3) 0)))))

/-- One round of the Bernoulli rejection loop. -/
def bernRound : NCode (k + 16) := .seq bernPre (.seq (bitsLoop (sc k 1) (sc k 2) (sc k 3) (sc k 4)) bernPost)

/-- The Bernoulli rejection loop (entered with variable 0 nonzero). -/
def bernLoop : NCode (k + 16) := N.while_ bernRound

/-- The inside of `Rand.bernoulli q`: one round. -/
def bernP (q : ℚ) : Rand (Option Bool) :=
  .bind (.work 1 (bitSize q)) fun _ => .bind (bits (Nat.log2 q.den + 1)) fun u =>
    .pure (if u < q.den then some (decide (u < q.num.toNat)) else none)

theorem bernoulli_eq (q : ℚ) : bernoulli q = Rand.loop (bernP q) := rfl

/-- The state after a round with outcome `o`. -/
def bernOut (ν : Val (k + 16)) (o : Option Bool) : Val (k + 16) :=
  Function.update (Function.update (Function.update (Function.update (Function.update ν 0
    (if o = none then 1 else 0)) (sc k 5) (if o = some true then 1 else 0)) (sc k 1) 0) (sc k 2) 0) (sc k 3) 0

/-- The registers a round expects. -/
def BernReady (q : ℚ) (ν : Val (k + 16)) : Prop :=
  ν (sc k 3) = 0 ∧ ν (sc k 4) = 1 ∧ ν (sc k 6) = q.num.toNat ∧ ν (sc k 7) = q.den ∧
    ν (sc k 8) = Nat.log2 q.den + 1

theorem bernPre_det : DetA (bernPre (k := k))
    (fun ν => Function.update (Function.update (Function.update ν 0 (ν (sc k 8))) (sc k 1) 0) (sc k 2) 1)
    (fun ν => (nK (nA (k + 16) 0) (nsz ν) : ℝ≥0∞) +
      ((nK (nA (k + 16) 0) (nsz (Function.update ν 0 (ν (sc k 8)))) : ℝ≥0∞) +
        (nK (nA (k + 16) (Nat.size 1)) (nsz (Function.update (Function.update ν 0 (ν (sc k 8))) (sc k 1) 0)) :
          ℝ≥0∞))) := by
  have h := (DetA.op _ _ (nCopyI (k := k + 16) 0 (sc k 8))).seq ((DetA.op _ _ (nSetI (sc k 1) 0)).seq
    (DetA.op _ _ (nSetI (sc k 2) 1)))
  refine h.congr (fun ν => rfl) (fun ν => ?_)
  simp only [Nat.size_zero]
  exact le_rfl

/-- The function of `bernPost`. -/
def bernPostF (ν : Val (k + 16)) : Val (k + 16) :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update ν (sc k 5) (decide (ν (sc k 1) < ν (sc k 6))).toNat) (sc k 3)
      (decide (ν (sc k 1) < ν (sc k 7))).toNat) 0 (ν (sc k 4) - (decide (ν (sc k 1) < ν (sc k 7))).toNat))
        (sc k 1) 0) (sc k 2) 0) (sc k 3) 0

theorem bernPost_det (M : ℕ) (hM : 1 ≤ M) : DetOn (bernPost (k := k)) (fun ν => msz ν ≤ M) bernPostF
    (fun _ => 6 * (nK (nA (k + 16) 0) ((k + 16) * (M + 1)) : ℝ≥0∞)) := by
  have h1 := nOp_msz (nLtI (k := k + 16) (sc k 5) (sc k 1) (sc k 6)) M
    (fun ν hν => msz_update_le' hν _ ((size_toNat_le _).trans hM))
  have h2 := nOp_msz (nLtI (k := k + 16) (sc k 3) (sc k 1) (sc k 7)) M
    (fun ν hν => msz_update_le' hν _ ((size_toNat_le _).trans hM))
  have h3 := nOp_msz (nSubI (k := k + 16) 0 (sc k 4) (sc k 3)) M
    (fun ν hν => msz_update_le' hν _ ((size_sub_le_msz ν _ _).trans hν))
  have h4 := nOp_msz (A := nA (k + 16) (Nat.size 0)) (nSetI (k := k + 16) (sc k 1) 0) M
    (fun ν hν => msz_update_le' hν _ (by simp))
  have h5 := nOp_msz (A := nA (k + 16) (Nat.size 0)) (nSetI (k := k + 16) (sc k 2) 0) M
    (fun ν hν => msz_update_le' hν _ (by simp))
  have h6 := nOp_msz (A := nA (k + 16) (Nat.size 0)) (nSetI (k := k + 16) (sc k 3) 0) M
    (fun ν hν => msz_update_le' hν _ (by simp))
  have hpres : ∀ {f : Val (k + 16) → Val (k + 16)}, (∀ ν, msz ν ≤ M → msz (f ν) ≤ M) →
      ∀ ν, msz ν ≤ M → msz (f ν) ≤ M := fun h => h
  have h := h1.seq (h2.seq (h3.seq (h4.seq (h5.seq h6 (fun ν hν => msz_update_le' hν _ (by simp)))
    (fun ν hν => msz_update_le' hν _ (by simp))) (fun ν hν => msz_update_le' hν _ ((size_sub_le_msz ν _ _).trans hν)))
    (fun ν hν => msz_update_le' hν _ ((size_toNat_le _).trans hM)))
    (fun ν hν => msz_update_le' hν _ ((size_toNat_le _).trans hM))
  refine h.mono (fun _ h => h) (fun ν _ => ?_) (fun ν _ => ?_)
  · unfold bernPostF
    funext i
    rcases fin_cases9 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    all_goals simp [Function.update_apply, *]
  · simp only [Nat.size_zero]
    have e : ((k + 16) * (M + 1)) = (k + 16) * (M + 1) := rfl
    push_cast; ring_nf; exact le_rfl

/-- The state after the preparation. -/
def bernPreF (ν : Val (k + 16)) : Val (k + 16) :=
  Function.update (Function.update (Function.update ν 0 (ν (sc k 8))) (sc k 1) 0) (sc k 2) 1

theorem bernRound_out (q : ℚ) (h1 : q ≤ 1) (ν : Val (k + 16)) (hν : BernReady q ν) (u : ℕ) :
    bernPostF (bitsFin (sc k 1) (sc k 2) (bernPreF ν) (Nat.log2 q.den + 1) u) =
      bernOut ν (if u < q.den then some (decide (u < q.num.toNat)) else none) := by
  obtain ⟨h3, h4, h6, h7, h8⟩ := hν
  have hnd : q.num.toNat ≤ q.den := by
    have : q.num ≤ q.den := Rat.num_le_denom_iff.2 h1
    omega
  unfold bernPostF bitsFin bernPreF bernOut
  funext i
  rcases fin_cases9 i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  all_goals simp [Function.update_apply, *]
  all_goals by_cases hu : u < q.den <;> by_cases hn : (u : ℤ) < q.num <;> simp [hu, hn] <;> omega

end Bern

end

end RM

end RegularSampling
