/-
  The main theorem, assembled from the skeleton leaves. This file contains no `sorry`; the remaining gaps are the
  leaves listed in formal/SKELETON.md.
-/
import RegularSampling.Concrete.Leaf

namespace RegularSampling

open scoped ENNReal

theorem exists_exact_poly_time_regular_sampler : MainStatement := by
  obtain ⟨P, U, M, q, r, hM, h⟩ := exists_full_algorithm
  refine ⟨M, hM, q, r + 1, fun n d hne => ?_⟩
  obtain ⟨hsar, hcost, ⟨hout, hsteps⟩, hlen⟩ := h n d hne
  have hleaves : (regTree n d).leaves (rootNode n) = regAdj n d := completions_root n d
  have hne' : ((regTree n d).leaves (rootNode n)).Nonempty := hleaves ▸ hne
  obtain ⟨heq, hsum⟩ := sampler_uniform (regTree n d) (P n d) (U n d) (rootNode n) hsar hne'
  rw [hleaves] at heq hsum
  refine ⟨hlen, ?_, ?_, ?_⟩
  · -- expected steps ≤ cost + 1 ≤ weightedCost / #graphs + 1 ≤ r(n) + 1
    have hc := sampler_cost (regTree n d) (P n d) (U n d) (rootNode n) hsar hne'
    rw [hleaves] at hc
    have hcard : ((regAdj n d).card : ℝ≥0∞) ≠ 0 := by
      simpa using Finset.card_ne_zero.2 hne
    have hdiv : weightedCost (regTree n d) (P n d) (U n d) (rootNode n) / (regAdj n d).card ≤ ((r.eval n : ℕ) : ℝ≥0∞) :=
      ENNReal.div_le_of_le_mul hcost
    calc M.expectedSteps (inputCode n d) ≤ (sampler (P n d) (rootNode n)).cost + 1 := hsteps
      _ ≤ ((r.eval n : ℕ) : ℝ≥0∞) + 1 := by gcongr; exact hc.trans hdiv
      _ = (((r + 1).eval n : ℕ) : ℝ≥0∞) := by simp
  · intro A hA B hB
    rw [hout, hout]
    exact heq A hA B hB
  · simp_rw [hout]
    exact hsum

end RegularSampling
