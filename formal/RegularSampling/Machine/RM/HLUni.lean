/-
  Certified numerics on the machine: the coin values of the uniform proposal, in HL.

  With unit weights the conditional-Bernoulli bias at position `t` of `L`, with `k` to choose, is `k / (L − t)`.
  `uniP` (layout of `HLCB`) writes `⌊2^j k / (L − t)⌋` into variable `5`, from `j` (variable `37`), `k` (`26`),
  `L` (`24`) and `t` (`25`). `uniP_HT` is its triple.
-/
import RegularSampling.Machine.RM.HLAdd

namespace RegularSampling

namespace RM

namespace HL

open Num FullParams

/-- `p := 2^j; q := p k; r := L − t; v := q / r`. -/
def uniP : HS 40 6 :=
  .seq (powB 2 37 1 2) (.seq (.op 3 .mul (.v 1) (.v 26)) (.seq (.op 4 .sub (.v 24) (.v 25)) (.op 5 .div (.v 3) (.v 4))))

/-- The inputs of `uniP`. -/
structure UIn (j k L t : ℕ) (σ : St 40 6) : Prop where
  hj : σ.s 37 = j
  hk : σ.s 26 = k
  hL : σ.s 24 = L
  ht : σ.s 25 = t

/-- The operation count of `uniP`. -/
def uniS (j : ℕ) : ℕ := 100 + j * 92 + (80 + (80 + 80))

theorem uniP_HT {O L : ℕ} {j k Ln t : ℕ} (hO1 : 1 ≤ O) (hO2 : 2 < O) (htL : t < Ln) (h2j : 2 ^ j < O)
    (hpow : 2 ^ j * k < O) (hLn : Ln < O) (hj : j < O) :
    HT O L (UIn j k Ln t) uniP (fun σ => σ.s 5 = ((2 ^ j * k / (Ln - t) : ℕ) : ℤ)) (uniS j) := by
  have h1 : HT O L (UIn j k Ln t) (powB 2 37 1 2)
      (fun σ => σ.s 1 = (2 : ℤ) ^ j ∧ σ.s 26 = k ∧ σ.s 24 = Ln ∧ σ.s 25 = t) (100 + j * 92) :=
    HT.of (fun σ hg hp => powB_safe hO1 2 (by norm_num) (by omega) (e := 37) (y := 1) (i := 2) (by decide) (by decide)
        (by decide) σ hg j hp.hj (by exact_mod_cast h2j) (by exact_mod_cast hj))
      (fun σ hp => by
        have r := powB_exec 2 (e := 37) (y := 1) (i := 2) (by decide) (by decide) (by decide) σ j hp.hj
        exact ⟨r.1, (r.2.1 26 (by decide) (by decide)).trans hp.hk, (r.2.1 24 (by decide) (by decide)).trans hp.hL,
          (r.2.1 25 (by decide) (by decide)).trans hp.ht⟩)
      (fun σ hp => powB_steps L 2 (e := 37) (y := 1) (i := 2) (by decide) (by decide) σ j hp.hj)
  have h2 : HT O L (fun σ => σ.s 1 = (2 : ℤ) ^ j ∧ σ.s 26 = k ∧ σ.s 24 = Ln ∧ σ.s 25 = t) (.op 3 .mul (.v 1) (.v 26))
      (fun σ => σ.s 3 = ((2 ^ j * k : ℕ) : ℤ) ∧ σ.s 24 = Ln ∧ σ.s 25 = t) 80 :=
    HT.op (a := 40) (b := 6) 3 .mul (Arg.ok_v 1) (Arg.ok_v 26) fun σ _ hp => by
      obtain ⟨e1, e26, e24, e25⟩ := hp
      refine ⟨?_, fun h => absurd h not_divmod_mul, ?_⟩
      · simp only [Op.f, Arg.eval, e1, e26]
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hpow
      · simp [setS, Op.f, Arg.eval, e1, e26, e24, e25]
  have h3 : HT O L (fun σ => σ.s 3 = ((2 ^ j * k : ℕ) : ℤ) ∧ σ.s 24 = Ln ∧ σ.s 25 = t) (.op 4 .sub (.v 24) (.v 25))
      (fun σ => σ.s 3 = ((2 ^ j * k : ℕ) : ℤ) ∧ σ.s 4 = ((Ln - t : ℕ) : ℤ)) 80 :=
    HT.op (a := 40) (b := 6) 4 .sub (Arg.ok_v 24) (Arg.ok_v 25) fun σ _ hp => by
      obtain ⟨e3, e24, e25⟩ := hp
      refine ⟨?_, fun h => absurd h not_divmod_sub, ?_⟩
      · simp only [Op.f, Arg.eval, e24, e25]
        rw [abs_lt]; constructor <;> omega
      · simp only [setS, Op.f, Arg.eval, e24, e25, e3]
        refine ⟨by simp [e3], by simp; omega⟩
  have h4 : HT O L (fun σ => σ.s 3 = ((2 ^ j * k : ℕ) : ℤ) ∧ σ.s 4 = ((Ln - t : ℕ) : ℤ)) (.op 5 .div (.v 3) (.v 4))
      (fun σ => σ.s 5 = ((2 ^ j * k / (Ln - t) : ℕ) : ℤ)) 80 :=
    HT.op (a := 40) (b := 6) 5 .div (Arg.ok_v 3) (Arg.ok_v 4) fun σ _ hp => by
      obtain ⟨e3, e4⟩ := hp
      have hq : ((2 ^ j * k : ℕ) : ℤ) / ((Ln - t : ℕ) : ℤ) = ((2 ^ j * k / (Ln - t) : ℕ) : ℤ) := by
        rw [Int.natCast_div]
      have hle : 2 ^ j * k / (Ln - t) ≤ 2 ^ j * k := Nat.div_le_self _ _
      refine ⟨?_, fun _ => ?_, ?_⟩
      · simp only [Op.f, Arg.eval, e3, e4, hq]
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast hle.trans_lt hpow
      · simp only [Arg.eval, e4]; omega
      · simp [setS, Op.f, Arg.eval, e3, e4, hq]
  exact (HT.seq hO1 h1 (HT.seq hO1 h2 (HT.seq hO1 h3 h4))).weaken (by unfold uniS; omega)

end HL

end RM

end RegularSampling
