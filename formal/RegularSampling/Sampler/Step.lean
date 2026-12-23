/-
  One SAR-BF step (full_proof.md I.5, V.2): proposal, base coins, Huber's factory, then the acceptance stage.
  The LEAF-COIN coins of fallback children (one FB run AND a rational coin) are an instance of `coinFor`.
-/
import RegularSampling.Prob.FactoryCost

namespace RegularSampling

open scoped ENNReal

/-- A SAR-BF step over child indices `ι`. The base coin draws `i ~ q` and flips `coinFor i`. Huber's factory with
constant `Bt` turns base coins into an event of probability `Bt · P(base coin) = Σ target`. On that event, the
acceptance stage repeats `i ~ q` and `coinFor i` until heads, and moves to `i`. -/
def sarbfStep {ι : Type} (q : Rand ι) (coinFor : ι → Rand Bool) (Bt ε : ℚ) : Rand (Option ι) :=
  .bind (Rand.huber (.bind q coinFor) Bt ε) fun h =>
    if h then
      .bind (Rand.loop (.bind q fun i => .bind (coinFor i) fun c => .pure (if c then some i else none)))
        fun i => .pure (some i)
    else .pure none

/-! ### Skeleton leaves (to be proved in M2) -/

/-- **Lemma SAR-BF (B2).**
* `q` is a proper distribution with point masses `qp i`;
* each base coin is proper, and `P(coinFor i = true) · qp i · Bt = target i` (this forces the envelope condition
  (E2) `target i ≤ qp i · Bt`, since the left side has a probability as a factor);
* the targets sum to at most `1 - ε` (superadditivity (E1) with slack).
Then the step moves to each `i` with probability exactly `target i`. -/
theorem sarbfStep_dist {ι : Type} (q : Rand ι) (qp : ι → ℝ≥0∞) (hq : ∀ i, q.dist i = qp i) (hqm : q.mass = 1)
    (coinFor : ι → Rand Bool) (hcm : ∀ i, (coinFor i).mass = 1) (target : ι → ℝ≥0∞) (Bt ε : ℚ)
    (hBt : 2 ≤ Bt) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hcoin : ∀ i, (coinFor i).dist true * qp i * ENNReal.ofReal Bt = target i)
    (hsum : ∑' i, target i ≤ ENNReal.ofReal (1 - ε)) (i : ι) :
    (sarbfStep q coinFor Bt ε).dist (some i) = target i := by
  classical
  set B : ℝ≥0∞ := ENNReal.ofReal Bt with hB
  have hB0 : B ≠ 0 := by rw [hB]; simp; exact_mod_cast (by linarith : (0 : ℚ) < Bt)
  have hBt' : B ≠ ⊤ := ENNReal.ofReal_ne_top
  set ρ : ℝ≥0∞ := ∑' i, target i with hρ
  have hε0' : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hρ1 : ρ ≤ 1 := hsum.trans (ENNReal.ofReal_le_one.2 (by linarith))
  -- per-index base-coin mass: qp i * coin(true) = target i / B
  have hti : ∀ i, qp i * (coinFor i).dist true = target i * B⁻¹ := by
    intro i
    rw [← hcoin i, mul_comm (qp i), mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hB0 hBt', mul_one]
  -- the base coin
  have hbase : (Rand.bind q coinFor).dist true = ρ * B⁻¹ := by
    rw [Rand.dist_bind]; simp_rw [hq, hti]; rw [ENNReal.tsum_mul_right]
  have hbmass : (Rand.bind q coinFor).mass = 1 := by
    rw [Rand.mass]; simp_rw [Rand.dist_bind]
    rw [ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left]
    have : ∀ j, ∑' b, (coinFor j).dist b = 1 := fun j => hcm j
    simp_rw [this, mul_one]; exact hqm
  have hBρ : ENNReal.ofReal Bt * (ρ * B⁻¹) = ρ := by
    rw [← hB, mul_comm, mul_assoc, ENNReal.inv_mul_cancel hB0 hBt', mul_one]
  have hh := Rand.huber_dist (Rand.bind q coinFor) (ρ * B⁻¹) hbase hbmass Bt ε (by linarith) hε0 hε1
    (by rw [hBρ]; exact hsum)
  rw [hBρ] at hh
  -- the acceptance loop
  set A : Rand (Option ι) := Rand.bind q fun i => Rand.bind (coinFor i) fun c => Rand.pure (if c then some i else none)
    with hA
  have hAsome : ∀ j, A.dist (some j) = target j * B⁻¹ := by
    intro j
    rw [hA, Rand.dist_bind, tsum_eq_single j]
    · rw [Rand.dist_bind, Rand.tsum_bool]
      simp [Rand.dist_pure, hq, ← hti]
    · intro k hk
      rw [Rand.dist_bind, Rand.tsum_bool]
      simp [Rand.dist_pure, hk]
  have hAmass : A.mass = 1 := by
    rw [Rand.mass, hA]; simp_rw [Rand.dist_bind]
    rw [ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left]
    have : ∀ j, ∑' o : Option ι, ∑' b, (coinFor j).dist b * (Rand.pure (if b then some j else none)).dist o = 1 := by
      intro j
      rw [ENNReal.tsum_comm]
      simp_rw [ENNReal.tsum_mul_left]
      have h1 : ∀ b : Bool, ∑' o : Option ι, (Rand.pure (if b then some j else none) : Rand (Option ι)).dist o = 1 :=
        fun b => by
          have := Rand.tsum_dist_pure_mul (if b then some j else none) (fun _ => (1 : ℝ≥0∞))
          simpa using this
      simp_rw [h1, mul_one]; exact hcm j
    simp_rw [this, mul_one]
    rw [← hqm, Rand.mass]
  have hAnone : 1 - A.dist none = ρ * B⁻¹ := by
    rw [Rand.mass, tsum_option] at hAmass
    simp_rw [hAsome] at hAmass
    rw [ENNReal.tsum_mul_right] at hAmass
    exact ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top (hAmass ▸ le_self_add))
      (by rw [add_comm]; exact hAmass.symm)
  -- assemble
  rw [sarbfStep, Rand.dist_bind, Rand.tsum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, Rand.dist_pure, reduceCtorEq, mul_zero, zero_add]
  rw [Rand.dist_bind, tsum_eq_single i (fun j hj => by simp [Rand.dist_pure, hj])]
  simp only [Rand.dist_pure, ↓reduceIte, mul_one]
  rw [hh.1, ← hA, Rand.dist_loop, hAsome, hAnone]
  by_cases hρ0 : ρ = 0
  · have : target i = 0 := by
      have := le_tsum target i
      rw [← hρ, hρ0] at this; exact le_antisymm this zero_le
    simp [hρ0, this]
  · have hρt : ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hρ1
    rw [ENNReal.mul_inv (Or.inl hρ0) (Or.inr (ENNReal.inv_ne_zero.2 hBt')), inv_inv]
    calc ρ * (target i * B⁻¹ * (ρ⁻¹ * B)) = target i * (ρ * ρ⁻¹) * (B⁻¹ * B) := by ring
      _ = target i := by rw [ENNReal.mul_inv_cancel hρ0 hρt, ENNReal.inv_mul_cancel hB0 hBt', mul_one, mul_one]

/-- **Cost of a SAR-BF step.** The factory's cost, plus the acceptance stage. The acceptance stage runs with
probability `Bt · p` (where `p` is the base coin's heads probability) and then takes `1/p` iterations in expectation,
so it contributes at most `Bt` iterations of (`q`, then a coin). -/
theorem sarbfStep_cost (e : ℕ) : ∃ K : ℕ, ∀ {ι : Type} (q : Rand ι) (coinFor : ι → Rand Bool) (Bt ε : ℚ) (c : ℝ≥0∞),
    q.mass = 1 → (∀ i, (coinFor i).mass = 1) → 2 ≤ Bt → 0 < ε → ε < 1 →
    ENNReal.ofReal Bt * (Rand.bind q coinFor).dist true ≤ ENNReal.ofReal (1 - ε) →
    (∀ i, (coinFor i).cost e ≤ c) →
      (sarbfStep q coinFor Bt ε).cost e ≤
        K * (ENNReal.ofReal (Bt / ε) * ((Rand.bitSize Bt + Rand.bitSize ε : ℕ) : ℝ≥0∞)) ^ K * (q.cost e + c + 1) := by
  obtain ⟨Kh, hKh⟩ := Rand.huber_cost e
  refine ⟨Kh + 1, ?_⟩
  intro ι q coinFor Bt ε c hqm hcm hBt hε0 hε1 hp hc
  classical
  set base : Rand Bool := Rand.bind q coinFor with hbase
  set p := base.dist true with hpdef
  have hqm' : ∑' i, q.dist i = 1 := hqm
  have hbmass : base.mass = 1 := by
    rw [Rand.mass]; simp_rw [hbase, Rand.dist_bind]
    rw [ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left]
    have : ∀ j, ∑' b, (coinFor j).dist b = 1 := fun j => hcm j
    simp_rw [this, mul_one]; exact hqm
  have hbcost : base.cost e ≤ q.cost e + c := by
    rw [hbase, Rand.cost_bind]
    gcongr
    calc ∑' i, q.dist i * (coinFor i).cost e ≤ ∑' i, q.dist i * c := by gcongr with i; exact hc i
      _ = c := by rw [ENNReal.tsum_mul_right, hqm', one_mul]
  have hH := hKh base p rfl hbmass Bt ε hBt hε0 hε1 hp
  have hdist := Rand.huber_dist base p rfl hbmass Bt ε (by linarith) hε0 hε1 hp
  -- the acceptance loop
  set A : Rand (Option ι) := Rand.bind q fun i => Rand.bind (coinFor i) fun b => Rand.pure (if b then some i else none)
    with hA
  have hAnone : 1 = p + A.dist none := by
    have hp' : p = ∑' i, q.dist i * (coinFor i).dist true := by rw [hpdef, hbase, Rand.dist_bind]
    have hn : A.dist none = ∑' i, q.dist i * (coinFor i).dist false := by
      rw [hA, Rand.dist_bind]
      refine tsum_congr fun i => ?_
      rw [Rand.dist_bind, Rand.tsum_bool]
      simp [Rand.dist_pure]
    rw [hp', hn, ← ENNReal.tsum_add]
    simp_rw [← mul_add]
    have : ∀ i, (coinFor i).dist true + (coinFor i).dist false = 1 := fun i => by
      have := hcm i; rw [Rand.mass, Rand.tsum_bool] at this; rw [add_comm]; exact this
    simp_rw [this, mul_one]; exact hqm'.symm
  have h1A : 1 - A.dist none = p :=
    ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top (hAnone ▸ le_add_self)) hAnone
  have hAcost : A.cost e ≤ q.cost e + c := by
    rw [hA, Rand.cost_bind]
    gcongr
    calc ∑' i, q.dist i * (Rand.bind (coinFor i) fun b => Rand.pure (if b then some i else none)).cost e
        ≤ ∑' i, q.dist i * c := by
          gcongr with i
          rw [Rand.cost_bind]
          simp only [Rand.cost_pure, mul_zero, tsum_zero, add_zero]
          exact hc i
      _ = c := by rw [ENNReal.tsum_mul_right, hqm', one_mul]
  -- the step's cost
  have hstep : (sarbfStep q coinFor Bt ε).cost e =
      (Rand.huber base Bt ε).cost e + ENNReal.ofReal Bt * p * (A.cost e * p⁻¹) := by
    rw [sarbfStep, Rand.cost_bind, Rand.tsum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, Rand.cost_pure, mul_zero, zero_add]
    rw [Rand.cost_bind]
    simp only [Rand.cost_pure, mul_zero, tsum_zero, add_zero]
    rw [Rand.cost_loop, ← hA, h1A, hdist.1]
  rw [hstep]
  set Y : ℝ≥0∞ := ((Rand.bitSize Bt + Rand.bitSize ε : ℕ) : ℝ≥0∞)
  set Z := ENNReal.ofReal (Bt / ε) * Y
  set X := q.cost e + c + 1
  have h0 : (0 : ℝ) < ε := by exact_mod_cast hε0
  have h1 : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hBt' : (2 : ℝ) ≤ Bt := by exact_mod_cast hBt
  have hY1 : 1 ≤ Y := by
    simp only [Y]; exact_mod_cast (by unfold Rand.bitSize; omega : 1 ≤ Rand.bitSize Bt + Rand.bitSize ε)
  have hBZ : ENNReal.ofReal Bt ≤ Z := by
    calc ENNReal.ofReal Bt ≤ ENNReal.ofReal (Bt / ε) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ h0]; nlinarith
      _ = ENNReal.ofReal (Bt / ε) * 1 := (mul_one _).symm
      _ ≤ Z := mul_le_mul' le_rfl hY1
  have hZ1 : 1 ≤ Z := by
    refine le_trans ?_ hBZ
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hacc : ENNReal.ofReal Bt * p * (A.cost e * p⁻¹) ≤ Z * X := by
    calc ENNReal.ofReal Bt * p * (A.cost e * p⁻¹) = ENNReal.ofReal Bt * (p * p⁻¹) * A.cost e := by ring
      _ ≤ Z * 1 * (q.cost e + c + 1) := by
          gcongr
          · exact ENNReal.mul_inv_le_one p
          · exact hAcost.trans le_self_add
      _ = Z * X := by rw [mul_one]
  have hhub : (Rand.huber base Bt ε).cost e ≤ Kh * Z ^ Kh * X := by
    refine hH.trans ?_
    gcongr
    exact add_le_add hbcost le_rfl
  calc (Rand.huber base Bt ε).cost e + ENNReal.ofReal Bt * p * (A.cost e * p⁻¹)
      ≤ Kh * Z ^ Kh * X + Z * X := add_le_add hhub hacc
    _ ≤ Kh * Z ^ (Kh + 1) * X + 1 * Z ^ (Kh + 1) * X := by
        refine add_le_add (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_right₀ hZ1 (by omega))) le_rfl) ?_
        rw [one_mul]; exact mul_le_mul' (le_self_pow₀ hZ1 (by omega)) le_rfl
    _ = ((Kh + 1 : ℕ) : ℝ≥0∞) * Z ^ (Kh + 1) * X := by push_cast; ring


/-- **Cost of a SAR-BF step**, with the coin costs bounded only on the support of the proposal. The factory's cost, plus the acceptance stage. The acceptance stage runs with
probability `Bt · p` (where `p` is the base coin's heads probability) and then takes `1/p` iterations in expectation,
so it contributes at most `Bt` iterations of (`q`, then a coin). -/
theorem sarbfStep_cost' (e : ℕ) : ∃ K : ℕ, ∀ {ι : Type} (q : Rand ι) (coinFor : ι → Rand Bool) (Bt ε : ℚ) (c : ℝ≥0∞),
    q.mass = 1 → (∀ i, (coinFor i).mass = 1) → 2 ≤ Bt → 0 < ε → ε < 1 →
    ENNReal.ofReal Bt * (Rand.bind q coinFor).dist true ≤ ENNReal.ofReal (1 - ε) →
    (∀ i, q.dist i ≠ 0 → (coinFor i).cost e ≤ c) →
      (sarbfStep q coinFor Bt ε).cost e ≤
        K * (ENNReal.ofReal (Bt / ε) * ((Rand.bitSize Bt + Rand.bitSize ε : ℕ) : ℝ≥0∞)) ^ K * (q.cost e + c + 1) := by
  obtain ⟨Kh, hKh⟩ := Rand.huber_cost e
  refine ⟨Kh + 1, ?_⟩
  intro ι q coinFor Bt ε c hqm hcm hBt hε0 hε1 hp hc
  classical
  set base : Rand Bool := Rand.bind q coinFor with hbase
  set p := base.dist true with hpdef
  have hqm' : ∑' i, q.dist i = 1 := hqm
  have hbmass : base.mass = 1 := by
    rw [Rand.mass]; simp_rw [hbase, Rand.dist_bind]
    rw [ENNReal.tsum_comm]; simp_rw [ENNReal.tsum_mul_left]
    have : ∀ j, ∑' b, (coinFor j).dist b = 1 := fun j => hcm j
    simp_rw [this, mul_one]; exact hqm
  have hbcost : base.cost e ≤ q.cost e + c := by
    rw [hbase, Rand.cost_bind]
    gcongr
    calc ∑' i, q.dist i * (coinFor i).cost e ≤ ∑' i, q.dist i * c := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          by_cases hi : q.dist i = 0
          · simp [hi]
          · exact mul_le_mul_right (hc i hi) _
      _ = c := by rw [ENNReal.tsum_mul_right, hqm', one_mul]
  have hH := hKh base p rfl hbmass Bt ε hBt hε0 hε1 hp
  have hdist := Rand.huber_dist base p rfl hbmass Bt ε (by linarith) hε0 hε1 hp
  -- the acceptance loop
  set A : Rand (Option ι) := Rand.bind q fun i => Rand.bind (coinFor i) fun b => Rand.pure (if b then some i else none)
    with hA
  have hAnone : 1 = p + A.dist none := by
    have hp' : p = ∑' i, q.dist i * (coinFor i).dist true := by rw [hpdef, hbase, Rand.dist_bind]
    have hn : A.dist none = ∑' i, q.dist i * (coinFor i).dist false := by
      rw [hA, Rand.dist_bind]
      refine tsum_congr fun i => ?_
      rw [Rand.dist_bind, Rand.tsum_bool]
      simp [Rand.dist_pure]
    rw [hp', hn, ← ENNReal.tsum_add]
    simp_rw [← mul_add]
    have : ∀ i, (coinFor i).dist true + (coinFor i).dist false = 1 := fun i => by
      have := hcm i; rw [Rand.mass, Rand.tsum_bool] at this; rw [add_comm]; exact this
    simp_rw [this, mul_one]; exact hqm'.symm
  have h1A : 1 - A.dist none = p :=
    ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top ENNReal.one_ne_top (hAnone ▸ le_add_self)) hAnone
  have hAcost : A.cost e ≤ q.cost e + c := by
    rw [hA, Rand.cost_bind]
    gcongr
    calc ∑' i, q.dist i * (Rand.bind (coinFor i) fun b => Rand.pure (if b then some i else none)).cost e
        ≤ ∑' i, q.dist i * c := by
          refine ENNReal.tsum_le_tsum fun i => ?_
          by_cases hi : q.dist i = 0
          · simp [hi]
          · refine mul_le_mul_right ?_ _
            rw [Rand.cost_bind]
            simp only [Rand.cost_pure, mul_zero, tsum_zero, add_zero]
            exact hc i hi
      _ = c := by rw [ENNReal.tsum_mul_right, hqm', one_mul]
  -- the step's cost
  have hstep : (sarbfStep q coinFor Bt ε).cost e =
      (Rand.huber base Bt ε).cost e + ENNReal.ofReal Bt * p * (A.cost e * p⁻¹) := by
    rw [sarbfStep, Rand.cost_bind, Rand.tsum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, Rand.cost_pure, mul_zero, zero_add]
    rw [Rand.cost_bind]
    simp only [Rand.cost_pure, mul_zero, tsum_zero, add_zero]
    rw [Rand.cost_loop, ← hA, h1A, hdist.1]
  rw [hstep]
  set Y : ℝ≥0∞ := ((Rand.bitSize Bt + Rand.bitSize ε : ℕ) : ℝ≥0∞)
  set Z := ENNReal.ofReal (Bt / ε) * Y
  set X := q.cost e + c + 1
  have h0 : (0 : ℝ) < ε := by exact_mod_cast hε0
  have h1 : (ε : ℝ) < 1 := by exact_mod_cast hε1
  have hBt' : (2 : ℝ) ≤ Bt := by exact_mod_cast hBt
  have hY1 : 1 ≤ Y := by
    simp only [Y]; exact_mod_cast (by unfold Rand.bitSize; omega : 1 ≤ Rand.bitSize Bt + Rand.bitSize ε)
  have hBZ : ENNReal.ofReal Bt ≤ Z := by
    calc ENNReal.ofReal Bt ≤ ENNReal.ofReal (Bt / ε) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [le_div_iff₀ h0]; nlinarith
      _ = ENNReal.ofReal (Bt / ε) * 1 := (mul_one _).symm
      _ ≤ Z := mul_le_mul' le_rfl hY1
  have hZ1 : 1 ≤ Z := by
    refine le_trans ?_ hBZ
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hacc : ENNReal.ofReal Bt * p * (A.cost e * p⁻¹) ≤ Z * X := by
    calc ENNReal.ofReal Bt * p * (A.cost e * p⁻¹) = ENNReal.ofReal Bt * (p * p⁻¹) * A.cost e := by ring
      _ ≤ Z * 1 * (q.cost e + c + 1) := by
          gcongr
          · exact ENNReal.mul_inv_le_one p
          · exact hAcost.trans le_self_add
      _ = Z * X := by rw [mul_one]
  have hhub : (Rand.huber base Bt ε).cost e ≤ Kh * Z ^ Kh * X := by
    refine hH.trans ?_
    gcongr
    exact add_le_add hbcost le_rfl
  calc (Rand.huber base Bt ε).cost e + ENNReal.ofReal Bt * p * (A.cost e * p⁻¹)
      ≤ Kh * Z ^ Kh * X + Z * X := add_le_add hhub hacc
    _ ≤ Kh * Z ^ (Kh + 1) * X + 1 * Z ^ (Kh + 1) * X := by
        refine add_le_add (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_right₀ hZ1 (by omega))) le_rfl) ?_
        rw [one_mul]; exact mul_le_mul' (le_self_pow₀ hZ1 (by omega)) le_rfl
    _ = ((Kh + 1 : ℕ) : ℝ≥0∞) * Z ^ (Kh + 1) * X := by push_cast; ring

/-- A SAR-BF step terminates almost surely. -/
theorem sarbfStep_mass {ι : Type} (q : Rand ι) (coinFor : ι → Rand Bool) (Bt ε : ℚ)
    (hqm : q.mass = 1) (hcm : ∀ i, (coinFor i).mass = 1) (hBt : 2 ≤ Bt) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hp : ENNReal.ofReal Bt * (Rand.bind q coinFor).dist true ≤ ENNReal.ofReal (1 - ε)) :
    (sarbfStep q coinFor Bt ε).mass = 1 := by
  classical
  set base : Rand Bool := Rand.bind q coinFor with hbase
  set p := base.dist true with hpdef
  have hbmass : base.mass = 1 := by
    rw [hbase]; exact (Rand.mass_bind q coinFor hcm).trans hqm
  have hdist := Rand.huber_dist base p rfl hbmass Bt ε (by linarith) hε0 hε1 hp
  set A : Rand (Option ι) := Rand.bind q fun i => Rand.bind (coinFor i) fun b => Rand.pure (if b then some i else none)
    with hA
  have hAm : A.mass = 1 := by
    rw [hA, Rand.mass_bind _ _ (fun i => by rw [Rand.mass_bind _ _ (fun b => Rand.mass_pure _)]; exact hcm i)]
    exact hqm
  have hAnone : A.dist none + p = 1 := by
    have hp' : p = ∑' i, q.dist i * (coinFor i).dist true := by rw [hpdef, hbase, Rand.dist_bind]
    have hn : A.dist none = ∑' i, q.dist i * (coinFor i).dist false := by
      rw [hA, Rand.dist_bind]
      refine tsum_congr fun i => ?_
      rw [Rand.dist_bind, Rand.tsum_bool]
      simp [Rand.dist_pure]
    rw [hp', hn, ← ENNReal.tsum_add]
    simp_rw [← mul_add]
    have : ∀ i, (coinFor i).dist false + (coinFor i).dist true = 1 := fun i => by
      have := hcm i; rw [Rand.mass, Rand.tsum_bool] at this; exact this
    simp_rw [this, mul_one]; exact hqm
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε0
  have hle : ENNReal.ofReal Bt * p ≤ 1 :=
    hp.trans (ENNReal.ofReal_le_one.2 (by linarith))
  rw [sarbfStep, Rand.mass_bind_eq, Rand.tsum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, Rand.mass_pure, mul_one]
  rw [Rand.mass_bind _ _ (fun _ => Rand.mass_pure _), hdist.1, hdist.2]
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hloop : (Rand.loop A).mass = 1 := by
      refine Rand.mass_loop A hAm ?_
      have : A.dist none = 1 - p := by
        rw [← hAnone, ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top ENNReal.one_ne_top (hAnone ▸ le_add_self))]
      rw [this]
      exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp0
    rw [hloop, mul_one]
    exact tsub_add_cancel_of_le hle

end RegularSampling
