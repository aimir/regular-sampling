/-
  V.5: summing the per-node bound along each path and over all d-regular graphs. The stage `m` contributes
  `P(n) N` plus `Q(n) E(ℓ) · #{G : G's path is near at ℓ}` for `ℓ ∈ {m, m + 1}`, and Part IV (`Rare.near_rare`) makes
  the latter `O((n + 2)³) N`.
-/
import RegularSampling.Full.NodeBound

namespace RegularSampling

namespace PathSumMain

open Finset NodeBound PathBound

open scoped ENNReal

variable {n : ℕ}

theorem root_m (n : ℕ) : (RegNode.root n).m = n := by simp [RegNode.m, RegNode.residual, RegNode.root]

/-- The stage function of the path of `G`. -/
noncomputable def fG (Θ : FullParams) (e Ks Kr Kc : ℕ) (CF : ℝ) (n d : ℕ) (G : Fin n → Fin n → Bool) (m : ℕ) : ℝ :=
  (Pn Θ e Ks Kr Kc n : ℝ) + (Qn Θ e Ks Kr Kc n : ℝ) *
    (PathSum.E (kap Θ Ks CF) Θ.Cstar e (Rare.Dk n d m) m * ind (NearAt Θ n d G m) +
      PathSum.E (kap Θ Ks CF) Θ.Cstar e (Rare.Dk n d (m + 1)) (m + 1) * ind (NearAt Θ n d G (m + 1)))

theorem fG_nonneg (Θ : FullParams) (e Ks Kr Kc : ℕ) (CF : ℝ) (n d : ℕ) (G : Fin n → Fin n → Bool) (m : ℕ) :
    0 ≤ fG Θ e Ks Kr Kc CF n d G m := by
  unfold fG
  have := PathSum.E_nonneg (kap Θ Ks CF) Θ.Cstar e (Rare.Dk n d m) m
  have := PathSum.E_nonneg (kap Θ Ks CF) Θ.Cstar e (Rare.Dk n d (m + 1)) (m + 1)
  have := ind_nonneg (NearAt Θ n d G m)
  have := ind_nonneg (NearAt Θ n d G (m + 1))
  positivity

theorem pathCost_le (Θ : FullParams) (e Ks Kr Kc : ℕ) (CF : ℝ) (m₀F : ℕ) (hS : Setting Θ e Ks Kr Kc CF m₀F)
    {d : ℕ} (h2 : 2 * d ≤ n - 1)
    (hEx : ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v)
    (G : Fin n → Fin n → Bool) :
    pathCost e (Θ.tree n d) (Θ.programs n d) G (RegNode.root n) ≤
      ∑ m ∈ range (n + 1), ENNReal.ofReal (fG Θ e Ks Kr Kc CF n d G m) := by
  have := pathCost_le_sum Θ e n d G (fun m => ENNReal.ofReal (fG Θ e Ks Kr Kc CF n d G m))
    (fun w hw hGw => node_bound Θ e Ks Kr Kc CF m₀F hS h2 hEx hw hGw) (RegNode.root n) Visitable.root
  rwa [root_m] at this

theorem sum_ind (Θ : FullParams) (n d m : ℕ) :
    ∑ G ∈ regAdj n d, ind (NearAt Θ n d G m) = (Rare.cnt n d (fun A => NearAt Θ n d A m) : ℝ) := by
  classical
  unfold Rare.cnt ind
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun G _ => ?_
  split_ifs <;> rfl

/-- The real polynomial bound of the averaged path cost. -/
noncomputable def Rn (Θ : FullParams) (e Ks Kr Kc : ℕ) (CF a c : ℝ) (n : ℕ) : ℝ :=
  (n + 1) * ((Pn Θ e Ks Kr Kc n : ℝ) +
    2 * (Qn Θ e Ks Kr Kc n : ℝ) * ((n : ℝ) + 2) ^ 2 * PathSum.Ccon (kap Θ Ks CF) Θ.Cstar a c e * (n + 1))

/-- **The averaged path cost (V.5).** Given the rarity bound of Part IV at rate `a ≥ 3(e+1)` with `c C* ≥ 3(e+1)`,
the total cost along the paths of all d-regular graphs is at most `R(n) N`. -/
theorem sum_le (Θ : FullParams) (e Ks Kr Kc : ℕ) (CF : ℝ) (m₀F : ℕ) (hS : Setting Θ e Ks Kr Kc CF m₀F)
    (a c : ℝ) (ha : 3 * ((e : ℝ) + 1) ≤ a) (hc : 0 < c) (hcC : 3 * ((e : ℝ) + 1) ≤ c * Θ.Cstar)
    {d : ℕ} (h2 : 2 * d ≤ n - 1)
    (hrare : ∀ m : ℕ, (Rare.cnt n d (fun A => NearAt Θ n d A m) : ℝ) ≤
      ((m : ℝ) + 1) ^ 2 * (Real.exp (-(a * m)) + n * Real.exp (-(c * Rare.Dk n d m ^ 2)) +
        Real.exp (-(c * m * Rare.Dk n d m))) * (regAdj n d).card)
    (hEx : ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v) :
    ∑ G ∈ regAdj n d, pathCost e (Θ.tree n d) (Θ.programs n d) G (RegNode.root n) ≤
      ENNReal.ofReal (Rn Θ e Ks Kr Kc CF a c n) * (regAdj n d).card := by
  classical
  set κ := kap Θ Ks CF with hκ
  set P := (Pn Θ e Ks Kr Kc n : ℝ) with hP
  set Q := (Qn Θ e Ks Kr Kc n : ℝ) with hQ
  set N := ((regAdj n d).card : ℝ) with hN
  set Cc := PathSum.Ccon κ Θ.Cstar a c e with hCc
  have hκ0 : 0 ≤ κ := by
    rw [hκ, kap]
    have h1 : 0 ≤ (Ks : ℝ) * Real.log 3 * Θ.Cenv :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) (by exact_mod_cast hS.hCenv)
    have h2 : 0 ≤ max CF 0 * (4 * (Θ.K : ℝ)) := mul_nonneg (le_max_right _ _) (by
      have : (2 : ℝ) ≤ Θ.K := by exact_mod_cast hS.hD.K_ge
      linarith)
    linarith
  have hC1 : (1 : ℝ) ≤ Θ.Cstar := by exact_mod_cast hS.hC1
  have hQ0 : 0 ≤ Q := Nat.cast_nonneg _
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  -- each near term is `O(n)` per graph
  have hterm : ∀ ℓ : ℕ, ℓ ≤ n + 1 → PathSum.E κ Θ.Cstar e (Rare.Dk n d ℓ) ℓ *
      (Rare.cnt n d (fun A => NearAt Θ n d A ℓ) : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * (Cc * (n + 1)) * N := by
    intro ℓ hℓ
    have hE0 := PathSum.E_nonneg κ Θ.Cstar e (Rare.Dk n d ℓ) ℓ
    have hnt := PathSum.near_term_le κ Θ.Cstar a c e n ℓ (Rare.Dk n d ℓ) hκ0 hC1 ha hc hcC (Dk_nonneg h2 ℓ)
      (Dk_le h2 ℓ)
    have hl : ((ℓ : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by
      have : (ℓ : ℝ) ≤ n + 1 := by exact_mod_cast hℓ
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hX0 : 0 ≤ Real.exp (-(a * ℓ)) + n * Real.exp (-(c * Rare.Dk n d ℓ ^ 2)) +
        Real.exp (-(c * ℓ * Rare.Dk n d ℓ)) := by positivity
    have hCc0 : 0 ≤ Cc * (n + 1) := le_trans (by positivity) hnt
    calc PathSum.E κ Θ.Cstar e (Rare.Dk n d ℓ) ℓ * (Rare.cnt n d (fun A => NearAt Θ n d A ℓ) : ℝ)
        ≤ PathSum.E κ Θ.Cstar e (Rare.Dk n d ℓ) ℓ * (((ℓ : ℝ) + 1) ^ 2 * (Real.exp (-(a * ℓ)) +
            n * Real.exp (-(c * Rare.Dk n d ℓ ^ 2)) + Real.exp (-(c * ℓ * Rare.Dk n d ℓ))) * N) :=
          mul_le_mul_of_nonneg_left (hrare ℓ) hE0
      _ = ((ℓ : ℝ) + 1) ^ 2 * (PathSum.E κ Θ.Cstar e (Rare.Dk n d ℓ) ℓ * (Real.exp (-(a * ℓ)) +
            n * Real.exp (-(c * Rare.Dk n d ℓ ^ 2)) + Real.exp (-(c * ℓ * Rare.Dk n d ℓ)))) * N := by ring
      _ ≤ ((n : ℝ) + 2) ^ 2 * (Cc * (n + 1)) * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul hl hnt (by positivity) (by positivity)) hN0
  -- the stage sums
  have hstage : ∀ m ∈ range (n + 1), ∑ G ∈ regAdj n d, fG Θ e Ks Kr Kc CF n d G m ≤
      (P + 2 * Q * ((n : ℝ) + 2) ^ 2 * Cc * (n + 1)) * N := by
    intro m hm
    have hm' : m ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hm)
    unfold fG
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_ind, sum_ind, Finset.sum_const, nsmul_eq_mul]
    have h1 := hterm m (by omega)
    have h2' := hterm (m + 1) (by omega)
    have : Q * (PathSum.E κ Θ.Cstar e (Rare.Dk n d m) m * (Rare.cnt n d (fun A => NearAt Θ n d A m) : ℝ) +
        PathSum.E κ Θ.Cstar e (Rare.Dk n d (m + 1)) (m + 1) * (Rare.cnt n d (fun A => NearAt Θ n d A (m + 1)) : ℝ)) ≤
        Q * (2 * (((n : ℝ) + 2) ^ 2 * (Cc * (n + 1)) * N)) :=
      mul_le_mul_of_nonneg_left (by linarith) hQ0
    nlinarith
  have hsum : ∑ G ∈ regAdj n d, ∑ m ∈ range (n + 1), fG Θ e Ks Kr Kc CF n d G m ≤ Rn Θ e Ks Kr Kc CF a c n * N := by
    rw [Finset.sum_comm]
    calc ∑ m ∈ range (n + 1), ∑ G ∈ regAdj n d, fG Θ e Ks Kr Kc CF n d G m ≤
          ∑ m ∈ range (n + 1), (P + 2 * Q * ((n : ℝ) + 2) ^ 2 * Cc * (n + 1)) * N := Finset.sum_le_sum hstage
      _ = Rn Θ e Ks Kr Kc CF a c n * N := by
          rw [Finset.sum_const, card_range, nsmul_eq_mul, Rn]; push_cast; ring
  calc ∑ G ∈ regAdj n d, pathCost e (Θ.tree n d) (Θ.programs n d) G (RegNode.root n)
      ≤ ∑ G ∈ regAdj n d, ∑ m ∈ range (n + 1), ENNReal.ofReal (fG Θ e Ks Kr Kc CF n d G m) :=
        Finset.sum_le_sum fun G _ => pathCost_le Θ e Ks Kr Kc CF m₀F hS h2 hEx G
    _ = ENNReal.ofReal (∑ G ∈ regAdj n d, ∑ m ∈ range (n + 1), fG Θ e Ks Kr Kc CF n d G m) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun G _ => Finset.sum_nonneg fun m _ => fG_nonneg _ _ _ _ _ _ _ _ _ _)]
        refine Finset.sum_congr rfl fun G _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun m _ => fG_nonneg _ _ _ _ _ _ _ _ _ _)]
    _ ≤ ENNReal.ofReal (Rn Θ e Ks Kr Kc CF a c n * N) := ENNReal.ofReal_le_ofReal hsum
    _ = ENNReal.ofReal (Rn Θ e Ks Kr Kc CF a c n) * (regAdj n d).card := by
        rw [ENNReal.ofReal_mul' hN0, hN, ENNReal.ofReal_natCast]

/-! ### Polynomial bounds -/

theorem Pn_bd (Θ : FullParams) (e Ks Kr Kc : ℕ) : PolyBdN (fun n => Pn Θ e Ks Kr Kc n) := by
  have h8 : PolyBdN (fun n => 8 ^ Θ.m0 n) := PolyBdN.eight_pow_m0 Θ.m₁
  have hm : PolyBdN (fun n => Θ.m0 n) := PolyBdN.m0 Θ.m₁
  unfold Pn baseCostN PhiB CS0 FBpoly DegSeq.stepBound
  polybd

theorem Qn_bd (Θ : FullParams) (e Ks Kr Kc : ℕ) : PolyBdN (fun n => Qn Θ e Ks Kr Kc n) := by
  have h8 : PolyBdN (fun n => 8 ^ Θ.m0 n) := PolyBdN.eight_pow_m0 Θ.m₁
  have hm : PolyBdN (fun n => Θ.m0 n) := PolyBdN.m0 Θ.m₁
  unfold Qn PhiB CS0 kmax QbaseN FBpoly DegSeq.stepBound
  polybd

theorem Rn_bd (Θ : FullParams) (e Ks Kr Kc : ℕ) (CF a c : ℝ) (hC : 0 ≤ PathSum.Ccon (kap Θ Ks CF) Θ.Cstar a c e) :
    PolyBd (fun n => Rn Θ e Ks Kr Kc CF a c n) := by
  have hA : PolyBd (fun n => (n : ℝ) + 1) := PolyBd.id.add (PolyBd.const 1 zero_le_one)
  have hB : PolyBd (fun n => (n : ℝ) + 2) := PolyBd.id.add (PolyBd.const 2 zero_le_two)
  unfold Rn
  exact hA.mul ((Pn_bd Θ e Ks Kr Kc).toReal.add (((((PolyBd.const 2 zero_le_two).mul (Qn_bd Θ e Ks Kr Kc).toReal).mul
    (hB.pow 2)).mul (PolyBd.const _ hC)).mul hA))

/-! ### The leaf `pathCost_of_design` -/

/-- **Path costs (V.5)**: the leaf `pathCost_of_design` of `Full/Split.lean`. The rate `a = 3(e + 1)` fixes Part IV's
`c`; then `C*₀ = ⌈3(e+1)/c⌉ + 1`; the factory constants `K_s, K_r, K_c` and FB-SUCC′(a) (with `C_D = 4K C*`) come next,
and `m₁₀` covers Part IV's, FB-SUCC′'s and II.1's thresholds. -/
theorem pathCost_main (e : ℕ) (ε K ηZ δZ B : ℚ) (hD : FullParams.Design ε K ηZ δZ B) :
    ∃ Cstar₀ : ℚ, 0 < Cstar₀ ∧ ∀ Cstar, Cstar₀ ≤ Cstar → ∀ cp Bstar Cenv Γ : ℚ, 0 < cp → 2 ≤ Bstar → 0 ≤ Cenv →
      3 ≤ Γ → ∃ m₁₀ : ℕ, ∀ m₁ : ℕ, m₁₀ ≤ m₁ → 2 * cp ≤ (m₁ : ℚ) ^ 3 →
        ∀ Θ : FullParams, Θ = ⟨ε, K, ηZ, δZ, B, m₁, cp, Γ, Bstar, Cenv, Cstar⟩ →
          (∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
            ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v) →
          ∃ r : Polynomial ℕ, ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
            ∑ G ∈ regAdj n d, pathCost e (Θ.tree n d) (Θ.programs n d) G (RegNode.root n) ≤
              ((r.eval n : ℕ) : ℝ≥0∞) * (regAdj n d).card := by
  have ha : (0 : ℝ) < 3 * ((e : ℝ) + 1) := by positivity
  obtain ⟨c, hc, m₀R, hR⟩ := Rare.near_rare ε K ηZ δZ B hD (3 * ((e : ℝ) + 1)) ha
  refine ⟨(⌈3 * ((e : ℝ) + 1) / c⌉₊ + 1 : ℕ), by positivity, ?_⟩
  intro Cstar hCs cp Bstar Cenv Γ _hcp _hBs hCe _hΓ
  have hC1 : (1 : ℚ) ≤ Cstar := le_trans (by exact_mod_cast Nat.le_add_left 1 _) hCs
  have hcC : 3 * ((e : ℝ) + 1) ≤ c * Cstar := by
    have h1 : 3 * ((e : ℝ) + 1) / c ≤ ⌈3 * ((e : ℝ) + 1) / c⌉₊ := Nat.le_ceil _
    have h2 : ((⌈3 * ((e : ℝ) + 1) / c⌉₊ + 1 : ℕ) : ℝ) ≤ (Cstar : ℝ) := by exact_mod_cast hCs
    push_cast at h2
    rw [div_le_iff₀ hc] at h1
    nlinarith
  have hε : (0 : ℝ) < ε := by exact_mod_cast hD.ε_pos
  have hε8 : (ε : ℝ) ≤ 1 / 8 := by have h := (Rat.cast_le (K := ℝ)).2 hD.ε_le; push_cast at h; exact h
  have hK : (2 : ℝ) ≤ K := by exact_mod_cast hD.K_ge
  have hCr : (1 : ℝ) ≤ Cstar := by exact_mod_cast hC1
  obtain ⟨Ks, hKs⟩ := sarbfStep_cost' e
  obtain ⟨Kr, hKr⟩ := Rand.realCoin_cost e
  obtain ⟨Kc, hKc⟩ := Rand.condBernoulli_cost e
  have hK1 : 1 ≤ 4 * (K : ℝ) / ((ε : ℝ) / 4) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hκ0 : 0 < (ε : ℝ) / 4 / (2 * (4 * K)) := by positivity
  have hκ1 : (ε : ℝ) / 4 / (2 * (4 * K)) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  obtain ⟨CF, m₀F, hFS⟩ := DegSeq.fb_succ (4 * (K : ℝ) / ((ε : ℝ) / 4)) ((ε : ℝ) / 4 / (2 * (4 * K)))
    (4 * K * Cstar) hK1 hκ0 hκ1 (by positivity)
  refine ⟨max (max m₀R m₀F) ⌈((2 / (ηZ : ℝ) + 4 * (2 + 4 * (K : ℝ)) / ε + 1) / (6 * B)) ^ 8⌉₊, ?_⟩
  intro m₁ hm₁ _hcube Θ hΘ hEx
  have hSet : Setting Θ e Ks Kr Kc CF m₀F := by
    subst hΘ
    exact ⟨hD, hC1, hCe, hKs, hKr, hKc, hFS, le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm₁),
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hm₁)⟩
  have hCc : 0 ≤ PathSum.Ccon (kap Θ Ks CF) Θ.Cstar (3 * ((e : ℝ) + 1)) c e := by
    unfold PathSum.Ccon; positivity
  obtain ⟨r, hr⟩ := PolyBd.exists_poly (Rn_bd Θ e Ks Kr Kc CF (3 * ((e : ℝ) + 1)) c hCc)
  refine ⟨r, fun n d h2 hne => ?_⟩
  have hm₀R : m₀R ≤ Θ.m₁ := by
    subst hΘ; exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm₁)
  have hrare : ∀ m : ℕ, (Rare.cnt n d (fun A => NearAt Θ n d A m) : ℝ) ≤
      ((m : ℝ) + 1) ^ 2 * (Real.exp (-(3 * ((e : ℝ) + 1) * m)) + n * Real.exp (-(c * Rare.Dk n d m ^ 2)) +
        Real.exp (-(c * m * Rare.Dk n d m))) * (regAdj n d).card := fun m =>
    hR Θ (by subst hΘ; rfl) (by subst hΘ; rfl) (by subst hΘ; rfl) (by subst hΘ; rfl) (by subst hΘ; rfl) hm₀R n d h2 m
  have hcC' : 3 * ((e : ℝ) + 1) ≤ c * Θ.Cstar := by subst hΘ; exact hcC
  refine (sum_le Θ e Ks Kr Kc CF m₀F hSet (3 * ((e : ℝ) + 1)) c le_rfl hc hcC' h2 hrare (hEx n d h2 hne)).trans ?_
  refine mul_le_mul' ?_ le_rfl
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (hr n)

end PathSumMain

end RegularSampling
