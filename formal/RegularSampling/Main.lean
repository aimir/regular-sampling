/-
  The main theorem, assembled from the skeleton leaves. This file contains no `sorry`; the remaining gaps are the
  leaves listed in formal/SKELETON.md.
-/
import RegularSampling.Concrete.Leaf

namespace RegularSampling

open scoped ENNReal

theorem exists_exact_poly_time_regular_sampler : MainStatement := by
  obtain ⟨P, U, M, T, S, k, r, hM, h⟩ := exists_full_algorithm
  refine ⟨M, T, S, hM, k * (r + 1), fun n d hne => ?_⟩
  obtain ⟨hsar, hcost, hout, htime⟩ := h n d hne
  have hleaves : (regTree n d).leaves (rootNode n) = regAdj n d := completions_root n d
  have hne' : ((regTree n d).leaves (rootNode n)).Nonempty := hleaves ▸ hne
  obtain ⟨heq, hsum⟩ := sampler_uniform (regTree n d) (P n d) (U n d) (rootNode n) hsar hne'
  rw [hleaves] at heq hsum
  refine ⟨?_, ?_, ?_⟩
  · -- running time ≤ k(n) (cost + 1) ≤ k(n) (weightedCost / #graphs + 1) ≤ k(n) (r(n) + 1)
    have hc := sampler_cost (regTree n d) (P n d) (U n d) (rootNode n) hsar hne'
    rw [hleaves] at hc
    have hdiv : weightedCost (regTree n d) (P n d) (U n d) (rootNode n) / (regAdj n d).card ≤ ((r.eval n : ℕ) : ℝ≥0∞) :=
      ENNReal.div_le_of_le_mul hcost
    calc M.expectedCost (inputCode n d) (fun ℓ => T.eval (ℓ + 1) + 1)
        ≤ ((k.eval n : ℕ) : ℝ≥0∞) * ((sampler (P n d) (rootNode n)).cost + 1) := htime
      _ ≤ ((k.eval n : ℕ) : ℝ≥0∞) * (((r.eval n : ℕ) : ℝ≥0∞) + 1) := by gcongr; exact hc.trans hdiv
      _ = (((k * (r + 1)).eval n : ℕ) : ℝ≥0∞) := by simp
  · intro A hA B hB
    rw [hout, hout]
    exact heq A hA B hB
  · simp_rw [hout]
    exact hsum

end RegularSampling
