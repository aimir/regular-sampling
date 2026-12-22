/-
  The switching samplers FB and FB′ (full_proof.md III.3): their exact per-graph output probability (Lemma CPROB with
  the hypotheses from `Pairing.lean`), termination, and success probabilities (Lemma FB-SUCC′).
-/
import RegularSampling.Graph.Inverse

namespace RegularSampling

open scoped ENNReal

namespace DegSeq

variable {n : ℕ} (D : DegSeq n)

/-! ### CPROB for FB and FB′, and termination -/

theorem graph_dist_of_run [DecidableEq τ] (S : SwitchSystem D.Pairing ζ τ) (t₀ : τ) (σ : ℚ)
    (hrun : ∀ π, S.run.dist (some π) =
      if π ∈ D.pairings ∧ S.stratum π = t₀ then ENNReal.ofReal σ else 0)
    (hfin : ∀ π ∈ D.pairings, S.stratum π = t₀ ↔ D.fbSystem.stratum π = some 0)
    (H : Fin n → Fin n → Bool) :
    (Rand.map (Option.map D.graphOf) S.run).dist (some H) =
      if H ∈ D.graphs then ENNReal.ofReal (((σ * ∏ j ∈ D.R, ((D.y j).factorial : ℚ) : ℚ)) : ℝ) else 0 := by
  classical
  rw [Rand.dist_map_eq, tsum_option]
  simp only [Option.map_none, reduceCtorEq, ↓reduceIte, zero_add, Option.map_some, Option.some.injEq]
  have hterm : ∀ π, (if D.graphOf π = H then S.run.dist (some π) else 0) =
      if π ∈ D.pairings.filter (fun π => D.fbSystem.stratum π = some 0 ∧ D.graphOf π = H)
        then ENNReal.ofReal σ else 0 := by
    intro π
    rw [hrun]
    by_cases hp : π ∈ D.pairings
    · by_cases hg : D.graphOf π = H
      · simp [hp, hg, hfin π hp]
      · simp [hg]
    · simp [hp]
  simp_rw [hterm]
  rw [tsum_fintype, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  split_ifs with hH
  · rw [card_final_graphOf D H hH]
    have hcast : (((σ * ∏ j ∈ D.R, ((D.y j).factorial : ℚ) : ℚ)) : ℝ) =
        (σ : ℝ) * ((∏ j ∈ D.R, (D.y j).factorial : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, ENNReal.ofReal_mul' (Nat.cast_nonneg _), ENNReal.ofReal_natCast, mul_comm]
  · have : D.pairings.filter (fun π => D.fbSystem.stratum π = some 0 ∧ D.graphOf π = H) = ∅ := by
      ext π
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hp hs hg
      exact hH (hg ▸ final_graphOf_mem D π hp hs)
    rw [this]; simp

/-- **CPROB for FB.** One FB run outputs each simple graph on `R` with degrees `y` with probability exactly `cFB`,
and outputs nothing else. -/
theorem fbGraph_dist (H : Fin n → Fin n → Bool) :
    D.fbGraph.dist (some H) = if H ∈ D.graphs then ENNReal.ofReal D.cFB else 0 := by
  have hrun : ∀ π, D.fbSystem.run.dist (some π) =
      if π ∈ D.pairings ∧ D.fbSystem.stratum π = some 0 then ENNReal.ofReal (D.fbSystem.sigma (some 0)) else 0 := by
    intro π
    rw [D.fbSystem.run_dist D.fb_init D.fb_slots D.fb_move D.fb_blo π]
    have hfin : D.fbSystem.final (D.fbSystem.stratum π) = true ↔ D.fbSystem.stratum π = some 0 := by
      simp [fbSystem]
    by_cases hp : π ∈ D.pairings
    · by_cases hs : D.fbSystem.stratum π = some 0
      · have h1 : π ∈ D.fbSystem.states ∧ D.fbSystem.stratum π ∈ D.fbSystem.strata ∧
            D.fbSystem.final (D.fbSystem.stratum π) = true := ⟨hp, by rw [hs]; simp [fbSystem], hfin.2 hs⟩
        rw [if_pos h1, if_pos ⟨hp, hs⟩, hs]
      · rw [if_neg (fun h => hs (hfin.1 h.2.2)), if_neg (fun h => hs h.2)]
    · rw [if_neg (fun h => hp h.1), if_neg (fun h => hp h.1)]
  rw [fbGraph, graph_dist_of_run D D.fbSystem (some 0) _ hrun (fun π _ => Iff.rfl), cFB]

/-- **CPROB for FB′.** -/
theorem fbpGraph_dist (H : Fin n → Fin n → Bool) :
    D.fbpGraph.dist (some H) = if H ∈ D.graphs then ENNReal.ofReal D.cFBp else 0 := by
  have hrun : ∀ π, D.fbpSystem.run.dist (some π) =
      if π ∈ D.pairings ∧ D.fbpSystem.stratum π = some (0, 0) then
        ENNReal.ofReal (D.fbpSystem.sigma (some (0, 0))) else 0 := by
    intro π
    rw [D.fbpSystem.run_dist D.fbp_init D.fbp_slots D.fbp_move D.fbp_blo π]
    have hfin : D.fbpSystem.final (D.fbpSystem.stratum π) = true ↔ D.fbpSystem.stratum π = some (0, 0) := by
      simp [fbpSystem]
    by_cases hp : π ∈ D.pairings
    · by_cases hs : D.fbpSystem.stratum π = some (0, 0)
      · have h1 : π ∈ D.fbpSystem.states ∧ D.fbpSystem.stratum π ∈ D.fbpSystem.strata ∧
            D.fbpSystem.final (D.fbpSystem.stratum π) = true := ⟨hp, by rw [hs]; simp [fbpSystem], hfin.2 hs⟩
        rw [if_pos h1, if_pos ⟨hp, hs⟩, hs]
      · rw [if_neg (fun h => hs (hfin.1 h.2.2)), if_neg (fun h => hs h.2)]
    · rw [if_neg (fun h => hp h.1), if_neg (fun h => hp h.1)]
  rw [fbpGraph, graph_dist_of_run D D.fbpSystem (some (0, 0)) _ hrun (D.fbp_final_iff), cFBp]

/-- **FB terminates**: its run is a ranked iteration (the rank of the stratum drops at every switching). -/
theorem fbGraph_mass : D.fbGraph.mass = 1 := by
  rw [fbGraph, Rand.mass_map]; exact D.fbSystem.run_mass D.fb_init D.fb_move D.fb_blo

/-- **FB′ terminates.** -/
theorem fbpGraph_mass : D.fbpGraph.mass = 1 := by
  rw [fbpGraph, Rand.mass_map]; exact D.fbpSystem.run_mass D.fbp_init D.fbp_move D.fbp_blo

theorem cFB_nonneg : 0 ≤ D.cFB :=
  mul_nonneg (D.fbSystem.sigma_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)

theorem cFBp_nonneg : 0 ≤ D.cFBp :=
  mul_nonneg (D.fbpSystem.sigma_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)

/-- **Lemma FB-SUCC′ (a)** (milestone M3). For fixed `K₁ ≥ 1`, `0 < κ ≤ 1` and `C_D`, there are `C_FB` and `m₀` such
that, for a graphical degree sequence on `m ≥ m₀` vertices with average degree `D̄ ≥ 1`, `Δ ≤ K₁D̄`, `M₂ ≥ κMD̄` and `D̄ ≤ C_D √m`, FB succeeds with
probability at least `e^{−C_FB D̄}`. -/
theorem fb_succ (K₁ κ C_D : ℝ) (hK : 1 ≤ K₁) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 < C_D) :
    ∃ C_FB : ℝ, ∃ m₀ : ℕ, ∀ (n : ℕ) (D : DegSeq n), D.graphs.Nonempty → m₀ ≤ D.R.card → 1 ≤ D.avgDeg → (D.maxDeg : ℝ) ≤ K₁ * D.avgDeg →
      κ * D.M * D.avgDeg ≤ D.M2 → D.avgDeg ^ 2 ≤ C_D ^ 2 * D.R.card →
        Real.exp (-(C_FB * D.avgDeg)) ≤ D.cFB * D.graphs.card := by
  sorry

/-- **Lemma FB-SUCC′ (b)** (milestone M3). For fixed `K₁ ≥ 1` and `0 < κ ≤ 1` there are `η > 0` and `m₀` such that,
for a graphical degree sequence on `m ≥ m₀` vertices with `D̄ ≥ 1`, `Δ ≤ K₁D̄`, `M₂ ≥ κMD̄` and `D̄³ ≤ η m`, FB′ succeeds with probability at least
`1/3`. -/
theorem fbp_succ (K₁ κ : ℝ) (hK : 1 ≤ K₁) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, ∀ (n : ℕ) (D : DegSeq n), D.graphs.Nonempty → m₀ ≤ D.R.card → 1 ≤ D.avgDeg → (D.maxDeg : ℝ) ≤ K₁ * D.avgDeg →
      κ * D.M * D.avgDeg ≤ D.M2 → D.avgDeg ^ 3 ≤ η * D.R.card →
        (1 : ℝ) / 3 ≤ D.cFBp * D.graphs.card := by
  sorry

end DegSeq

end RegularSampling
