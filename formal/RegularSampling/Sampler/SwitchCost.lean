/-
  The cost of a run of an f/b-rejection switching sampler (Lemma CPROB's sampler): a uniform initial state, then at
  most `rankBound + 1` steps (the stratum's rank drops at every switching), each costing at most `c`.
-/
import RegularSampling.Sampler.Switching

namespace RegularSampling

open scoped ENNReal

namespace SwitchSystem

variable {X ζ τ : Type} (S : SwitchSystem X ζ τ)

open Classical in
/-- **Cost of a run**: the initial uniform draw plus `(rankBound + 1)` steps of cost at most `c` each. -/
theorem run_cost_le (e : ℕ)
    (h_init : ∀ t, S.initial t = true → t ∈ S.strata)
    (h_move : ∀ x ∈ S.states, S.stratum x ∈ S.strata → S.final (S.stratum x) = false →
      ∀ z ∈ S.slots x, ∀ x', S.move x z = some x' →
        x' ∈ S.states ∧ S.stratum x' ∈ S.strata ∧ S.rank (S.stratum x') < S.rank (S.stratum x))
    (c : ℝ≥0∞) (hc : ∀ x ∈ S.states, S.stratum x ∈ S.strata → (S.body x).cost e ≤ c) :
    S.run.cost e ≤ (Rand.uniform S.states).cost e + (S.rankBound + 1) * c := by
  by_cases hst : S.states.Nonempty
  swap
  · rw [run_empty S (Finset.not_nonempty_iff_eq_empty.1 hst), Rand.cost_pure]; exact zero_le
  rw [run_eq S hst, Rand.cost_bind]
  gcongr
  -- the potential `Φ(x) = (rank + 1) c` on valid states
  set Φ : X → ℝ≥0∞ := fun x => if x ∈ S.states ∧ S.stratum x ∈ S.strata then (S.rank (S.stratum x) + 1) * c
    else ⊤ with hΦ
  have hsup : ∀ x, (⨆ N, Rand.iterCostAux (fun s y => (S.body s).dist y) (fun s => (S.body s).cost e) N x) ≤ Φ x := by
    intro x
    refine Rand.iterCost_le_of_super _ _ Φ (fun s => ?_) x
    by_cases hv : s ∈ S.states ∧ S.stratum s ∈ S.strata
    swap
    · simp [hΦ, hv]
    unfold Rand.costOp
    have hΦs : Φ s = (S.rank (S.stratum s) + 1) * c := by simp [hΦ, hv]
    rw [hΦs]
    -- each continuation lands on a valid state of lower rank
    have hcont : ∀ y : X ⊕ Option X, (S.body s).dist y * Sum.elim Φ (fun _ => 0) y ≤
        (S.body s).dist y * (S.rank (S.stratum s) * c) := by
      intro y
      rcases y with y | y
      · by_cases hD : (S.body s).dist (.inl y) = 0
        · simp [hD]
        · have hD' : S.D s (.inl y) ≠ 0 := hD
          rw [D_inl] at hD'
          split_ifs at hD' with hfs
          · have hne : ((S.slots s).filter fun z => S.move s z = some y).Nonempty := by
              by_contra h
              rw [Finset.not_nonempty_iff_eq_empty] at h
              simp [h] at hD'
            obtain ⟨z, hz⟩ := hne
            rw [Finset.mem_filter] at hz
            obtain ⟨hy1, hy2, hy3⟩ := h_move s hv.1 hv.2 hfs.1 z hz.1 y hz.2
            simp only [Sum.elim_inl, hΦ, hy1, hy2, and_self, ↓reduceIte]
            gcongr
            have : (S.rank (S.stratum y) : ℝ≥0∞) + 1 ≤ S.rank (S.stratum s) := by
              exact_mod_cast hy3
            exact this
          · exact absurd rfl hD'
      · simp
    calc (S.body s).cost e + ∑' y, (S.body s).dist y * Sum.elim Φ (fun _ => 0) y
        ≤ c + ∑' y, (S.body s).dist y * (S.rank (S.stratum s) * c) :=
          add_le_add (hc s hv.1 hv.2) (tsum_le_tsum hcont)
      _ = c + (S.body s).mass * (S.rank (S.stratum s) * c) := by rw [ENNReal.tsum_mul_right]; rfl
      _ ≤ c + 1 * (S.rank (S.stratum s) * c) := by gcongr; exact Rand.mass_le_one _
      _ = (S.rank (S.stratum s) + 1) * c := by ring
  -- the initial state
  calc ∑' x₀, (Rand.uniform S.states).dist x₀ *
        (if S.initial (S.stratum x₀) then Rand.iter x₀ S.body else Rand.pure none).cost e
      ≤ ∑' x₀, (Rand.uniform S.states).dist x₀ * ((S.rankBound + 1) * c) := by
        refine tsum_le_tsum (fun x₀ => ?_)
        by_cases hx : (Rand.uniform S.states).dist x₀ = 0
        · simp [hx]
        · gcongr
          have hx₀ : x₀ ∈ S.states := by
            by_contra h; exact hx (by rw [Rand.uniform_dist _ hst]; simp [h])
          split_ifs with hi
          · rw [Rand.cost_iter]
            refine (hsup x₀).trans ?_
            have hst' : S.stratum x₀ ∈ S.strata := h_init _ hi
            simp only [hΦ, hx₀, hst', and_self, ↓reduceIte]
            gcongr
            exact_mod_cast Finset.le_sup hst'
          · rw [Rand.cost_pure]; exact zero_le
    _ = (Rand.uniform S.states).mass * ((S.rankBound + 1) * c) := by rw [ENNReal.tsum_mul_right]; rfl
    _ ≤ 1 * ((S.rankBound + 1) * c) := by gcongr; exact Rand.mass_le_one _
    _ = (S.rankBound + 1) * c := one_mul _

open Classical in
/-- **Cost of one step**: the work of a switching, a uniform slot, and one acceptance coin. -/
theorem body_cost_le (e : ℕ) (x : X) (B : ℝ≥0∞)
    (hB : ∀ z ∈ S.slots x, ∀ x', S.move x z = some x' →
      (Rand.bernoulli ((S.blo (S.stratum x) (S.stratum x') : ℚ) / S.bcount (S.stratum x) x')).cost e ≤ B) :
    (S.body x).cost e ≤ (S.stepWork * (S.stepSize + 1) ^ e : ℕ) + (Rand.uniform (S.slots x)).cost e + B := by
  unfold body
  split_ifs with hf hs
  · rw [Rand.cost_pure]; exact zero_le
  · rw [Rand.cost_bind_work, Rand.cost_bind, add_assoc]
    gcongr
    refine (tsum_le_tsum (g := fun z => (Rand.uniform (S.slots x)).dist z * B) (fun z => ?_)).trans ?_
    · by_cases hz : z ∈ S.slots x
      · refine mul_le_mul_right ?_ _
        split
        · rw [Rand.cost_pure]; exact zero_le
        · rename_i x' hm
          rw [Rand.cost_bind]
          refine le_trans (le_of_eq ?_) (hB z hz x' hm)
          simp [Rand.cost_pure]
      · have : (Rand.uniform (S.slots x)).dist z = 0 := by rw [Rand.uniform_dist _ hs]; simp [hz]
        simp [this]
    · rw [ENNReal.tsum_mul_right]
      calc (Rand.uniform (S.slots x)).mass * B ≤ 1 * B := by gcongr; exact Rand.mass_le_one _
        _ = B := one_mul B
  · rw [Rand.cost_pure]; exact zero_le

end SwitchSystem

/-! ### Bit sizes -/

theorem log2_le_of_le_pow {x k : ℕ} (h : x ≤ 2 ^ k) : Nat.log2 x ≤ k := by
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · subst h0; simp
  · rw [Nat.log2_eq_log_two]
    exact (Nat.log_mono_right h).trans (by rw [Nat.log_pow (by norm_num)])

theorem log2_le_self (x : ℕ) : Nat.log2 x ≤ x := by
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · subst h0; simp
  · exact log2_le_of_le_pow (Nat.lt_two_pow_self).le

/-- `bitSize (a/b) ≤ log₂ a + log₂ b + 2` for naturals. -/
theorem bitSize_natDiv_le (a b : ℕ) : Rand.bitSize ((a : ℚ) / b) ≤ Nat.log2 a + Nat.log2 b + 2 := by
  unfold Rand.bitSize
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp
  have hq : ((a : ℚ) / b) = Rat.divInt a b := by rw [Rat.divInt_eq_div]; push_cast; rfl
  have hden : ((a : ℚ) / b).den ≤ b := by
    have h := Rat.den_dvd a b
    rw [← hq] at h
    have h' : ((a : ℚ) / b).den ∣ b := by exact_mod_cast h
    exact Nat.le_of_dvd hb h'
  have hnum : ((a : ℚ) / b).num.natAbs ≤ a := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; simp
    have h := Rat.num_dvd (a : ℤ) (b := (b : ℤ)) (by exact_mod_cast hb.ne')
    rw [← hq] at h
    have h' := Int.natAbs_dvd_natAbs.2 h
    simp only [Int.natAbs_natCast] at h'
    exact Nat.le_of_dvd ha h'
  have h1 : Nat.log2 ((a : ℚ) / b).num.natAbs ≤ Nat.log2 a := by
    rcases Nat.eq_zero_or_pos ((a : ℚ) / b).num.natAbs with h0 | h0
    · rw [h0]; simp
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hnum
  have h2 : Nat.log2 ((a : ℚ) / b).den ≤ Nat.log2 b := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hden
  omega

end RegularSampling
