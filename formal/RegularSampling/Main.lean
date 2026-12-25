/-
  The main theorem, assembled from the top-level leaves of `Full/Leaves.lean`. This file contains no `sorry`; the
  remaining gaps are the leaves listed in formal/SKELETON.md.
-/
import RegularSampling.Full.MachineTop

namespace RegularSampling

open scoped ENNReal

/-- The SAR part, in the range `2d ≤ n − 1`: equal probabilities, total probability 1, and polynomial cost. -/
theorem sar_part (Θ : FullParams) (e : ℕ)
    (hexact : ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
      ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v)
    (r : Polynomial ℕ)
    (hr : ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
      weightedCost e (Θ.tree n d) (Θ.programs n d) (Θ.U n d) (RegNode.root n) ≤
        ((r.eval n : ℕ) : ℝ≥0∞) * (regAdj n d).card)
    (n d : ℕ) (h2 : 2 * d ≤ n - 1) (hne : (regAdj n d).Nonempty) :
    (∀ A ∈ regAdj n d, ∀ B ∈ regAdj n d,
      (sampler (Θ.programs n d) (RegNode.root n)).dist A = (sampler (Θ.programs n d) (RegNode.root n)).dist B) ∧
    ∑ A ∈ regAdj n d, (sampler (Θ.programs n d) (RegNode.root n)).dist A = 1 ∧
    (sampler (Θ.programs n d) (RegNode.root n)).cost e ≤ ((r.eval n : ℕ) : ℝ≥0∞) := by
  have hsar := Θ.exact_of_conds n d (hexact n d h2 hne)
  have hleaves : (Θ.tree n d).leaves (RegNode.root n) = regAdj n d := completions_root n d
  have hne' : ((Θ.tree n d).leaves (RegNode.root n)).Nonempty := hleaves ▸ hne
  obtain ⟨heq, hsum⟩ := sampler_uniform (Θ.tree n d) (Θ.programs n d) (Θ.U n d) (RegNode.root n) hsar hne'
  have hc := sampler_cost (Θ.tree n d) (Θ.programs n d) (Θ.U n d) (RegNode.root n) e hsar hne'
  rw [hleaves] at heq hsum hc
  exact ⟨heq, hsum, hc.trans (ENNReal.div_le_of_le_mul (hr n d h2 hne))⟩

theorem dist_map_complAdj {n : ℕ} (P : Rand (Fin n → Fin n → Bool)) (A : Fin n → Fin n → Bool) :
    (Rand.map complAdj P).dist A = P.dist (complAdj A) := by
  have := Rand.map_dist_injective complAdj complAdj_injective P (complAdj A)
  rwa [complAdj_complAdj] at this

/-- Polynomials with natural coefficients are monotone. -/
theorem natPoly_eval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial m c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h m)

theorem exists_exact_poly_time_regular_sampler : MainStatement := by
  obtain ⟨e, hmach⟩ := FullParams.exists_machine
  obtain ⟨Θ, hsupp, hexact, r, hr⟩ := FullParams.exists_params e
  obtain ⟨M, T, S, k, hM, hreal⟩ := hmach Θ hsupp hexact
  refine ⟨M, T, S, hM, k.comp (Polynomial.C 2 * Polynomial.X) * (r + 1), fun n d hn hne => ?_⟩
  obtain ⟨hout, htime⟩ := hreal n d hne
  -- With `n ≥ 1`, a d-regular graph forces `d < n`, so the input length is at most `2n`.
  have hkn : k.eval (n + d) ≤ (k.comp (Polynomial.C 2 * Polynomial.X)).eval n := by
    have hd := le_of_regAdj_nonempty hn hne
    simp only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact natPoly_eval_mono k (by omega)
  -- The sampler's output law on `regAdj n d` and its cost bound.
  have hlaw : (∀ A ∈ regAdj n d, ∀ B ∈ regAdj n d, (Θ.sampler n d).dist A = (Θ.sampler n d).dist B) ∧
      ∑ A ∈ regAdj n d, (Θ.sampler n d).dist A = 1 ∧ (Θ.sampler n d).cost e ≤ ((r.eval n : ℕ) : ℝ≥0∞) := by
    by_cases hc : n ≤ 2 * d
    · -- complement: sample an (n − 1 − d)-regular graph
      have himg := complAdj_regAdj n d hne
      have h2 : 2 * (n - 1 - d) ≤ n - 1 := by omega
      have hne' : (regAdj n (n - 1 - d)).Nonempty := by
        rw [← himg] at hne; exact Finset.image_nonempty.1 hne
      obtain ⟨heq, hsum, hcost⟩ := sar_part Θ e hexact r hr n (n - 1 - d) h2 hne'
      have hmem : ∀ A ∈ regAdj n d, complAdj A ∈ regAdj n (n - 1 - d) := by
        intro A hA
        rw [← himg] at hA
        obtain ⟨A', hA', rfl⟩ := Finset.mem_image.1 hA
        rwa [complAdj_complAdj]
      simp only [FullParams.sampler, hc, ↓reduceIte, dist_map_complAdj, Rand.map_cost]
      refine ⟨fun A hA B hB => heq _ (hmem A hA) _ (hmem B hB), ?_, hcost⟩
      rw [← himg, Finset.sum_image (fun A _ B _ h => complAdj_injective h)]
      simpa only [complAdj_complAdj] using hsum
    · have h2 : 2 * d ≤ n - 1 := by omega
      simp only [FullParams.sampler, hc, ↓reduceIte]
      exact sar_part Θ e hexact r hr n d h2 hne
  obtain ⟨heq, hsum, hcost⟩ := hlaw
  refine ⟨?_, ?_, ?_⟩
  · calc M.expectedCost (inputCode n d) (fun ℓ => T.eval (ℓ + 1) + 1)
        ≤ ((k.eval (n + d) : ℕ) : ℝ≥0∞) * ((Θ.sampler n d).cost e + 1) := htime
      _ ≤ (((k.comp (Polynomial.C 2 * Polynomial.X)).eval n : ℕ) : ℝ≥0∞) * (((r.eval n : ℕ) : ℝ≥0∞) + 1) := by
          gcongr
      _ = (((k.comp (Polynomial.C 2 * Polynomial.X) * (r + 1)).eval n : ℕ) : ℝ≥0∞) := by simp
  · intro A hA B hB
    rw [hout, hout]
    exact heq A hA B hB
  · simp_rw [hout]
    exact hsum

end RegularSampling
