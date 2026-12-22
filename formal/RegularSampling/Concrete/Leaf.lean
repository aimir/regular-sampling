/-
  The concrete existence leaf: SAR-FULL's node programs, upper bounds and a coin machine realizing it.
  M1b decomposes this leaf into the explicit [IM] theorems, the switching lemmas, the running-time lemmas and the
  implementation.
-/
import RegularSampling.Concrete.RegTree
import RegularSampling.Machine.Realize

namespace RegularSampling

open scoped ENNReal

/-- **Skeleton leaf (to be decomposed in M1b).** There are node programs `P n d` (SAR-FULL), upper bounds `U n d`, a
coin machine `M` whose transition map runs within polynomial time and space bounds `T` and `S`, and polynomials `k`
and `r`, such that whenever a d-regular graph on `n` vertices exists:
1. the SAR hypotheses hold below the root (exact step laws and exact terminal laws, which encode (E1)–(E4));
2. the `U`-weighted cost of the tree is at most `r(n)` times the number of d-regular graphs (running time);
3. `M` realizes the sampler on input `(n, d)` at overhead `k(n)`, for the step cost of the main statement. -/
theorem exists_full_algorithm :
    ∃ (P : (n d : ℕ) → NodePrograms (RegNode n) (Fin n → Fin n → Bool))
      (U : (n d : ℕ) → RegNode n → ℝ≥0∞) (M : CoinMachine) (T S k r : Polynomial ℕ),
      Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength M.step encBits encBits
        (fun ℓ => T.eval ℓ) (fun ℓ => S.eval ℓ) ∧
      ∀ n d : ℕ, (regAdj n d).Nonempty →
        SARHyp (regTree n d) (P n d) (U n d) (rootNode n) ∧
        weightedCost (regTree n d) (P n d) (U n d) (rootNode n) ≤ ((r.eval n : ℕ) : ℝ≥0∞) * (regAdj n d).card ∧
        Realizes M (inputCode n d) n (sampler (P n d) (rootNode n)) (fun ℓ => T.eval (ℓ + 1) + 1)
          ((k.eval n : ℕ) : ℝ≥0∞) := by
  sorry

end RegularSampling
