/-
  The three top-level leaves of SAR-FULL, from which `Main.lean` proves the main statement:
  * `exact_of_conds` (B4): the per-node conditions (E1)–(E4) give the SAR hypotheses (framework, milestone M2);
  * `exists_params` (D9 and E): for every size exponent `e` there are parameters for which (E1)–(E4) hold at every
    visitable node and the weighted cost is polynomial (analytic core M4, running time M3);
  * `exists_machine` (F4 with A2): for some size exponent `e`, every parameter choice is realized by a coin machine with
    a polynomial-time transition map (implementation M5).
  The quantifiers are ordered so that they combine: `exists_machine` fixes `e`, then `exists_params` picks the
  parameters for that `e` (the cost of BASE grows like `8^{m(e+1)}`, so the fallback split `C_*` depends on `e`).
-/
import RegularSampling.Full.Exact
import RegularSampling.Full.Split
import RegularSampling.Machine.Realize

namespace RegularSampling

open scoped ENNReal

namespace FullParams

/-- **Generic exactness of SAR-FULL (B4)**, from Lemmas SAR-BF, LEAF-COIN, HANDOFF, CPROB and BASE. -/
theorem exact_of_conds (Θ : FullParams) (n d : ℕ)
    (h : ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v) :
    SARHyp (Θ.tree n d) (Θ.programs n d) (Θ.U n d) (RegNode.root n) :=
  Θ.exact_of_conds' n d h

/-- **Parameters (V.1) for which SAR-FULL is exact and runs in expected polynomial time**, in the range
`2d ≤ n − 1`. Proved from the three leaves of `Full/Split.lean`: exactness (`exact_of_design`, V.3), the visit bound
`U ≤ A·N` (`visit_of_design`) and the path-cost bound (`pathCost_of_design`, V.5), through
`weightedCost_le_pathCost`. The constants are chosen in the order of V.1: design, then `C_*` (depending on `e`), then
the literature constants, then `m₁`. -/
theorem exists_params (e : ℕ) : ∃ Θ : FullParams,
    (∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
      ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v) ∧
    ∃ r : Polynomial ℕ, ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
      weightedCost e (Θ.tree n d) (Θ.programs n d) (Θ.U n d) (RegNode.root n) ≤
        ((r.eval n : ℕ) : ℝ≥0∞) * (regAdj n d).card := by
  obtain ⟨ε, K, ηZ, δZ, B, hD⟩ := exists_design
  obtain ⟨Cstar, hCpos, hcost⟩ := pathCost_of_design e ε K ηZ δZ B hD
  obtain ⟨cp₀, Bs₀, Ce₀, m₀, hex⟩ := exact_of_design ε K ηZ δZ B Cstar hD hCpos
  obtain ⟨cp₁, Bs₁, Ce₁, m₁', hvis⟩ := visit_of_design ε K ηZ δZ B Cstar hD hCpos
  obtain ⟨cp, hcp⟩ : ∃ cp : ℚ, cp = max (max cp₀ cp₁) 1 := ⟨_, rfl⟩
  obtain ⟨Bs, hBs⟩ : ∃ Bs : ℚ, Bs = max (max Bs₀ Bs₁) 2 := ⟨_, rfl⟩
  obtain ⟨Ce, hCe⟩ : ∃ Ce : ℚ, Ce = max (max Ce₀ Ce₁) 0 := ⟨_, rfl⟩
  have hcp1 : 1 ≤ cp := by rw [hcp]; exact le_max_right _ _
  have hBs2 : 2 ≤ Bs := by rw [hBs]; exact le_max_right _ _
  have hCe0 : 0 ≤ Ce := by rw [hCe]; exact le_max_right _ _
  obtain ⟨m₂, hm₂⟩ := hcost Cstar le_rfl cp Bs Ce 3 (by linarith) hBs2 hCe0 (by norm_num)
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℕ, m₁ = max (max m₀ m₁') (max m₂ (2 * ⌈cp⌉₊ + 1)) := ⟨_, rfl⟩
  have hcube : 2 * cp ≤ (m₁ : ℚ) ^ 3 := by
    have h1 : cp ≤ (⌈cp⌉₊ : ℚ) := Nat.le_ceil cp
    have h2 : 2 * ⌈cp⌉₊ + 1 ≤ m₁ := by rw [hm₁]; exact le_max_of_le_right (le_max_right _ _)
    have h3 : m₁ ≤ m₁ ^ 3 := Nat.le_self_pow (by norm_num) m₁
    have h4 : ((2 * ⌈cp⌉₊ + 1 : ℕ) : ℚ) ≤ ((m₁ ^ 3 : ℕ) : ℚ) := by exact_mod_cast h2.trans h3
    push_cast at h4
    linarith
  set Θ : FullParams := ⟨ε, K, ηZ, δZ, B, m₁, cp, 3, Bs, Ce, Cstar⟩ with hΘ
  have hdes : Θ.HasDesign ε K ηZ δZ B Cstar := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have a1 : cp₀ ≤ cp := by rw [hcp]; exact le_max_of_le_left (le_max_left _ _)
  have a2 : cp₁ ≤ cp := by rw [hcp]; exact le_max_of_le_left (le_max_right _ _)
  have b1 : Bs₀ ≤ Bs := by rw [hBs]; exact le_max_of_le_left (le_max_left _ _)
  have b2 : Bs₁ ≤ Bs := by rw [hBs]; exact le_max_of_le_left (le_max_right _ _)
  have c1 : Ce₀ ≤ Ce := by rw [hCe]; exact le_max_of_le_left (le_max_left _ _)
  have c2 : Ce₁ ≤ Ce := by rw [hCe]; exact le_max_of_le_left (le_max_right _ _)
  have d1 : m₀ ≤ m₁ := by rw [hm₁]; exact le_max_of_le_left (le_max_left _ _)
  have d2 : m₁' ≤ m₁ := by rw [hm₁]; exact le_max_of_le_left (le_max_right _ _)
  have d3 : m₂ ≤ m₁ := by rw [hm₁]; exact le_max_of_le_right (le_max_left _ _)
  have hab0 : Θ.Above cp₀ Bs₀ Ce₀ m₀ := ⟨a1, b1, c1, le_rfl, d1, hcube⟩
  have hab1 : Θ.Above cp₁ Bs₁ Ce₁ m₁' := ⟨a2, b2, c2, le_rfl, d2, hcube⟩
  have hexact := hex Θ hdes hab0
  obtain ⟨A, hAtop, hA⟩ := hvis Θ hdes hab1
  obtain ⟨r, hr⟩ := hm₂ m₁ d3 hcube Θ rfl hexact
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hAtop.ne
  refine ⟨Θ, hexact, Polynomial.C k * r, fun n d h2 hne => ?_⟩
  have hw := weightedCost_le_pathCost e (Θ.tree n d) (Θ.programs n d) (Θ.U n d) A (RegNode.root n)
    (fun w hw => hA n d h2 hne w hw)
  have hleaves : (Θ.tree n d).leaves (RegNode.root n) = regAdj n d := completions_root n d
  rw [hleaves] at hw
  calc weightedCost e (Θ.tree n d) (Θ.programs n d) (Θ.U n d) (RegNode.root n)
      ≤ A * ∑ G ∈ regAdj n d, pathCost e (Θ.tree n d) (Θ.programs n d) G (RegNode.root n) := hw
    _ ≤ (k : ℝ≥0∞) * (((r.eval n : ℕ) : ℝ≥0∞) * (regAdj n d).card) := by
        have hk' : A ≤ (k : ℝ≥0∞) := hk.le
        gcongr
        exact hr n d h2 hne
    _ = (((Polynomial.C k * r).eval n : ℕ) : ℝ≥0∞) * (regAdj n d).card := by
        rw [Polynomial.eval_mul, Polynomial.eval_C]; push_cast; ring

/-- **Implementation**: one coin machine per parameter choice, with a polynomial-time transition map, realizing
SAR-FULL's output distribution with polynomial overhead over its declared cost (size exponent `e`). This needs
Turing-machine arithmetic, certified numerics for the coin biases (`β*`, `F_p`, counts, CPROB constants), and the
compilation of `Rand` programs (A2). -/
theorem exists_machine : ∃ e : ℕ, ∀ Θ : FullParams, ∃ (M : CoinMachine) (T S k : Polynomial ℕ),
    Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength M.step encBits encBits
      (fun ℓ => T.eval ℓ) (fun ℓ => S.eval ℓ) ∧
    ∀ n d, (regAdj n d).Nonempty →
      Realizes M (inputCode n d) n (Θ.sampler n d) (fun ℓ => T.eval (ℓ + 1) + 1) e ((k.eval n : ℕ) : ℝ≥0∞) := by
  sorry

end FullParams

end RegularSampling
