/-
  V.5: the cost of each node program of SAR-FULL. BASE costs `8^m`-work plus a uniform completion; FB-fallback repeats
  FB, so it costs one run divided by FB's success probability `c_FB · N`; HAND-OFF is one FB′ run; a formula node is
  one SAR-BF step (`sarbfStep_cost`), whose base coins cost `poly(m)` except at BASE-type children.
-/
import RegularSampling.Full.ExactDesign
import RegularSampling.Graph.FBCost

namespace RegularSampling

namespace NodeCost

open Finset RegNode FullParams

open scoped ENNReal

variable {n : ℕ}

/-! ### FB's success probability as a mass -/

theorem fb_success (D : DegSeq n) : 1 - D.fbGraph.dist none = ENNReal.ofReal (D.cFB * D.graphs.card) := by
  classical
  have hm := D.fbGraph_mass
  unfold Rand.mass at hm
  rw [tsum_option] at hm
  have hs : ∑' H, D.fbGraph.dist (some H) = ENNReal.ofReal (D.cFB * D.graphs.card) := by
    simp_rw [D.fbGraph_dist]
    rw [tsum_eq_sum (s := D.graphs) (fun H hH => by simp [hH]), Finset.sum_ite_mem, Finset.inter_self,
      Finset.sum_const, nsmul_eq_mul, mul_comm, ENNReal.ofReal_mul (by exact_mod_cast DegSeq.cFB_nonneg _),
      ENNReal.ofReal_natCast]
  rw [hs] at hm
  have hne : D.fbGraph.dist none ≠ ⊤ := by
    have h1 : D.fbGraph.dist none ≤ D.fbGraph.dist none + ENNReal.ofReal (D.cFB * D.graphs.card) := le_self_add
    rw [hm] at h1
    exact ne_top_of_le_ne_top ENNReal.one_ne_top h1
  rw [← hm, ENNReal.add_sub_cancel_left hne]

variable (Θ : FullParams) (d : ℕ) (v : RegNode n)

/-! ### Terminal nodes -/

theorem termProg_cost_base (h : Θ.nodeType d v = .base ∨ Θ.nodeType d v = .baseFallback)
    (hne : (v.completions d).Nonempty) (e : ℕ) :
    (Θ.termProg d v).cost e ≤
      (baseWork v * (baseWork v + 1) ^ e + 4 * (n * n + 2) ^ (e + 1) : ℕ) := by
  have hc : (v.completions d).card ≤ 2 ^ (n * n) := by
    calc (v.completions d).card ≤ Fintype.card (Fin n → Fin n → Bool) := Finset.card_le_univ _
      _ = 2 ^ (n * n) := by simp [pow_mul]
  have hu := DegSeq.uniform_cost_le' e _ hne hc
  have ht : Θ.termProg d v = .bind (.work (baseWork v) (baseWork v)) fun _ => Rand.map some (Rand.uniform (v.completions d)) := by
    unfold termProg; rcases h with h | h <;> rw [h]
  rw [ht, Rand.cost_bind_work, Rand.cost_map]
  push_cast
  gcongr
  exact_mod_cast hu

theorem termProg_cost_fb (h : Θ.nodeType d v = .fbFallback) (e : ℕ) :
    (Θ.termProg d v).cost e =
      (resDS d v).fbGraph.cost e * (ENNReal.ofReal ((resDS d v).cFB * (resDS d v).graphs.card))⁻¹ := by
  classical
  have ht : Θ.termProg d v = Rand.loop (Rand.map (fun o => o.map v.fill |>.map some) (resDS d v).fbGraph) := by
    unfold termProg; rw [h]
  rw [ht, Rand.cost_loop, Rand.cost_map, ← fb_success]
  congr 3
  rw [Rand.dist_map_eq, tsum_option]
  simp

theorem termProg_cost_handoff (h : Θ.nodeType d v = .handoff) (e : ℕ) :
    (Θ.termProg d v).cost e = (resDS d v).fbpGraph.cost e := by
  have ht : Θ.termProg d v = Rand.map (Option.map v.fill) (resDS d v).fbpGraph := by
    unfold termProg; rw [h]
  rw [ht, Rand.cost_map]

/-! ### Formula nodes -/

theorem qp_eq_zero {u : Fin n} {S : Finset (Fin n)} (hS : S ∉ v.nbhds d u) : qp d v u S = 0 := by
  simp [qp, hS]

theorem coinFor_cost_le (e Kr : ℕ) (hKr : ∀ (x : ℝ) (c : ℕ), (Rand.realCoin x c).cost e ≤ (Kr * (c + 1) ^ (e + 1) : ℕ))
    (u : Fin n) (S : Finset (Fin n)) (CS : ℕ) (hCS : Θ.coinSize d (v.expose u S) ≤ CS) (hfw : formulaWork v ≤ CS)
    (FBc : ℝ≥0∞) (hFB : Θ.nodeType d (v.expose u S) = .fbFallback → (resDS d (v.expose u S)).fbGraph.cost e ≤ FBc) :
    (Θ.coinFor d v u S).cost e ≤ FBc + (Kr * (CS + 1) ^ (e + 1) : ℕ) := by
  have hmono : ∀ c ≤ CS, (Kr * (c + 1) ^ (e + 1) : ℕ) ≤ Kr * (CS + 1) ^ (e + 1) := fun c hc =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  unfold coinFor
  dsimp only
  split_ifs with hfb
  · rw [Rand.cost_bind]
    gcongr
    · exact hFB hfb
    · calc ∑' o, (resDS d (v.expose u S)).fbGraph.dist o * (if o.isSome = true then
            Rand.realCoin (1 / ((resDS d (v.expose u S)).cFB * qp d v u S * Θ.Ureal d v * Θ.Btilde d v u))
              (formulaWork v) else Rand.pure false).cost e
          ≤ ∑' o, (resDS d (v.expose u S)).fbGraph.dist o * ((Kr * (CS + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) := by
            refine ENNReal.tsum_le_tsum fun o => mul_le_mul_right ?_ _
            split_ifs
            · exact (hKr _ _).trans (by exact_mod_cast hmono _ hfw)
            · rw [Rand.cost_pure]; exact zero_le
        _ = (resDS d (v.expose u S)).fbGraph.mass * ((Kr * (CS + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) := by
            rw [ENNReal.tsum_mul_right]; rfl
        _ ≤ 1 * ((Kr * (CS + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) := by gcongr; exact Rand.mass_le_one _
        _ = _ := one_mul _
  · exact (hKr _ _).trans ((by exact_mod_cast hmono _ hCS : ((Kr * (Θ.coinSize d (v.expose u S) + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) ≤ _).trans
      le_add_self)

/-- **Cost of a step at a formula node** with `U(v) > 0`: the formula work plus one SAR-BF step whose base coins
cost at most `c` on the candidate neighbourhoods. -/
theorem stepProg_cost_le (e Ks : ℕ) (hKs : ∀ {ι : Type} (q : Rand ι) (coinFor : ι → Rand Bool) (Bt ε : ℚ) (c : ℝ≥0∞),
      q.mass = 1 → (∀ i, (coinFor i).mass = 1) → 2 ≤ Bt → 0 < ε → ε < 1 →
      ENNReal.ofReal Bt * (Rand.bind q coinFor).dist true ≤ ENNReal.ofReal (1 - ε) →
      (∀ i, q.dist i ≠ 0 → (coinFor i).cost e ≤ c) →
        (sarbfStep q coinFor Bt ε).cost e ≤
          Ks * (ENNReal.ofReal (Bt / ε) * ((Rand.bitSize Bt + Rand.bitSize ε : ℕ) : ℝ≥0∞)) ^ Ks * (q.cost e + c + 1))
    (hv : v.Consistent d) (hc : Θ.ExactConds n d v) (hU : 0 < Θ.Ureal d v)
    (hform : (Θ.nodeType d v).isFormula = true) (h : v.residual.Nonempty) (c : ℝ≥0∞)
    (hcoin : ∀ S ∈ v.nbhds d (RegNode.exposed (Θ.rule d) v h),
      (Θ.coinFor d v (RegNode.exposed (Θ.rule d) v h) S).cost e ≤ c) :
    (Θ.stepProg d v).cost e ≤ (formulaWork v * (formulaWork v + 1) ^ e : ℕ) +
      Ks * (ENNReal.ofReal (Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h) / slack v) *
        ((Rand.bitSize (Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h)) + Rand.bitSize (slack v) : ℕ) : ℝ≥0∞)) ^ Ks *
        ((proposal d v (RegNode.exposed (Θ.rule d) v h)).cost e + c + 1) := by
  classical
  obtain ⟨hiff, hrest⟩ := formula_conds Θ d v hform hc
  obtain ⟨hBt2, hE1, hE23, hE4⟩ := hrest hU h
  have hcover := (RegNode.completions_partition d (Θ.rule d) v h).2
  set u := RegNode.exposed (Θ.rule d) v h with hu
  have hch : RegNode.children d (Θ.rule d) v = (v.nbhds d u).image (v.expose u) := by
    unfold RegNode.children; rw [dif_pos h]
  have hcard : 0 < (v.completions d).card := hiff.2 hU
  have hnb : (v.nbhds d u).Nonempty := by
    obtain ⟨G, hG⟩ := Finset.card_pos.1 hcard
    rw [hcover, hch] at hG
    obtain ⟨c, hc', -⟩ := Finset.mem_biUnion.1 hG
    obtain ⟨S, hS, -⟩ := Finset.mem_image.1 hc'
    exact ⟨S, hS⟩
  have hk : v.resDeg d u ≤ (v.cands d u).card := Finset.powersetCard_nonempty.1 hnb
  have hm4 : 4 ≤ v.m := by
    have hm : ¬ v.m ≤ Θ.m0 n := by
      intro hle
      have : Θ.nodeType d v = .base := by simp [nodeType, hle]
      rw [this] at hform; simp [NodeType.isFormula] at hform
    have h3 : 3 ≤ Θ.m0 n := le_trans (by omega) (le_max_right _ _)
    omega
  have hsl0 : 0 < slack v := by unfold slack; positivity
  have hsl1 : slack v < 1 := by
    unfold slack
    rw [div_lt_one (by positivity)]
    have : (4 : ℚ) ≤ v.m := by exact_mod_cast hm4
    nlinarith
  have hBt0 : (0 : ℚ) < Θ.Btilde d v u := by linarith
  set target : Finset (Fin n) → ℝ≥0∞ := fun S =>
    if S ∈ v.nbhds d u then ENNReal.ofReal (Θ.Ureal d (v.expose u S) / Θ.Ureal d v) else 0 with htarget
  have hqp : ∀ S ∈ v.nbhds d u, 0 < qp d v u S := by
    intro S hS
    have hw : ∀ j, 0 < weight d v j := fun j => Real.exp_pos _
    have hE : 0 ≤ ((((v.cands d u).sort (· ≤ ·)).map (weight d v) : Multiset ℝ)).esymm (v.resDeg d u) :=
      Rand.esymm_nonneg _ (fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact (hw j).le) _
    have hc0 : (0 : ℝ) < (v.nbhds d u).card := by exact_mod_cast hnb.card_pos
    simp only [qp, hS, ↓reduceIte]
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (by norm_num) (div_nonneg (Finset.prod_nonneg fun j _ => (hw j).le) hE)) (by positivity)
  have hcoin' : ∀ S, (Θ.coinFor d v u S).dist true * ENNReal.ofReal (qp d v u S) *
      ENNReal.ofReal (Θ.Btilde d v u) = target S := by
    intro S
    by_cases hS : S ∈ v.nbhds d u
    · rw [htarget]; simp only [hS, ↓reduceIte]
      exact coinFor_true Θ d v h hv S hS hU hBt0 (hqp S hS) (hE23 S hS) (hE4 S hS)
    · have : qp d v u S = 0 := by simp [qp, hS]
      simp [this, htarget, hS]
  have hsum : ∑' S, target S ≤ ENNReal.ofReal (1 - (slack v : ℝ)) := by
    have hoff : ∀ S ∉ v.nbhds d u, target S = 0 := fun S hS => by simp only [htarget, hS, ↓reduceIte]
    rw [tsum_eq_sum (f := target) (s := v.nbhds d u) hoff]
    rw [Finset.sum_congr rfl (g := fun S => ENNReal.ofReal (Θ.Ureal d (v.expose u S) / Θ.Ureal d v))
        (fun S hS => by simp only [htarget, hS, ↓reduceIte]),
      ← ENNReal.ofReal_sum_of_nonneg (fun S _ => div_nonneg (Θ.Ureal_nonneg d _) hU.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Finset.sum_div, div_le_iff₀ hU]
    exact hE1
  have hpbase : ENNReal.ofReal (Θ.Btilde d v u) * (Rand.bind (proposal d v u) (Θ.coinFor d v u)).dist true ≤
      ENNReal.ofReal (1 - (slack v : ℚ)) := by
    rw [Rand.dist_bind, ← ENNReal.tsum_mul_left]
    have : ∀ S, ENNReal.ofReal (Θ.Btilde d v u) * ((proposal d v u).dist S * (Θ.coinFor d v u S).dist true) =
        target S := fun S => by rw [proposal_dist d v u hk, ← hcoin' S]; ring
    simp_rw [this]
    refine hsum.trans (le_of_eq ?_)
    push_cast; rfl
  have hstep : Θ.stepProg d v = .bind (.work (formulaWork v) (formulaWork v)) fun _ =>
      Rand.map (Option.map (v.expose u))
        (sarbfStep (proposal d v u) (Θ.coinFor d v u) (Θ.Btilde d v u) (slack v)) := by
    unfold stepProg; rw [dif_pos h]
  rw [hstep, Rand.cost_bind_work, Rand.cost_map]
  gcongr
  refine hKs (proposal d v u) (Θ.coinFor d v u) (Θ.Btilde d v u) (slack v) c (proposal_mass d v u hk)
    (coinFor_mass Θ d v u) hBt2 hsl0 hsl1 hpbase (fun S hS => ?_)
  have hS : S ∈ v.nbhds d u := by
    by_contra hS'
    apply hS
    rw [proposal_dist d v u hk, qp_eq_zero d v hS', ENNReal.ofReal_zero]
  exact hcoin S hS

/-! ### Bit sizes and the proposal -/

theorem bitSize_mul_three_pow (q : ℚ) (k : ℕ) : Rand.bitSize (q * 3 ^ k) ≤ Rand.bitSize q + 2 * k + 1 := by
  unfold Rand.bitSize
  have hq : q * 3 ^ k = Rat.divInt (q.num * 3 ^ k) q.den := by
    rw [Rat.divInt_eq_div]; push_cast
    conv_lhs => rw [← Rat.num_div_den q]
    ring
  have hden : (q * 3 ^ k).den ≤ q.den := by
    have h := Rat.den_dvd (q.num * 3 ^ k) q.den
    rw [← hq] at h
    have h' : (q * 3 ^ k).den ∣ q.den := by exact_mod_cast h
    exact Nat.le_of_dvd q.den_pos h'
  have hnum : (q * 3 ^ k).num.natAbs ≤ q.num.natAbs * 3 ^ k := by
    rcases eq_or_ne q.num 0 with h0 | h0
    · have : q = 0 := Rat.num_eq_zero.1 h0
      subst this; simp
    have h := Rat.num_dvd (q.num * 3 ^ k) (b := (q.den : ℤ)) (by exact_mod_cast q.den_pos.ne')
    rw [← hq] at h
    have h' := Int.natAbs_dvd_natAbs.2 h
    rw [Int.natAbs_mul, Int.natAbs_pow] at h'
    exact Nat.le_of_dvd (by positivity) (by simpa using h')
  have h1 : Nat.log2 (q * 3 ^ k).num.natAbs ≤ Nat.log2 q.num.natAbs + 2 * k + 1 := by
    rcases Nat.eq_zero_or_pos (q * 3 ^ k).num.natAbs with h0 | h0
    · rw [h0]; simp
    have hpos : 0 < q.num.natAbs := by
      rcases Nat.eq_zero_or_pos q.num.natAbs with h' | h'
      · rw [h', zero_mul] at hnum; omega
      · exact h'
    apply log2_le_of_le_pow
    calc (q * 3 ^ k).num.natAbs ≤ q.num.natAbs * 3 ^ k := hnum
      _ ≤ 2 ^ (Nat.log2 q.num.natAbs + 1) * 4 ^ k := Nat.mul_le_mul (Nat.lt_log2_self.le)
          (Nat.pow_le_pow_left (by norm_num) _)
      _ = 2 ^ (Nat.log2 q.num.natAbs + 2 * k + 1) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; ring_nf
  have h2 : Nat.log2 (q * 3 ^ k).den ≤ Nat.log2 q.den := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hden
  omega

theorem bitSize_slack (v : RegNode n) : Rand.bitSize (slack v) ≤ 2 * v.m ^ 2 + 2 := by
  have h : slack v = ((1 : ℕ) : ℚ) / ((2 * v.m ^ 2 : ℕ) : ℚ) := by unfold slack; push_cast; ring
  rw [h]
  refine (bitSize_natDiv_le 1 (2 * v.m ^ 2)).trans ?_
  have := log2_le_self (2 * v.m ^ 2)
  simp; omega

theorem proposal_cost_le (e Kc : ℕ) (hKc : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α → ℝ) (k c : ℕ),
      (Rand.condBernoulli l x k c).cost e ≤ (Kc * (l.length + 1) * (c + 1) ^ (e + 1) : ℕ))
    (u : Fin n) (hne : (v.nbhds d u).Nonempty) :
    (proposal d v u).cost e ≤ ((4 * 42 ^ (e + 1) : ℕ) : ℝ≥0∞) +
      ((Kc * (n + 1) * (formulaWork v + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) + ((4 * (n + 2) ^ (e + 1) : ℕ) : ℝ≥0∞) := by
  classical
  unfold proposal
  rw [Rand.cost_bind]
  have hb : (Rand.bernoulli (19 / 20)).cost e ≤ (4 * 42 ^ (e + 1) : ℕ) := by
    refine (Rand.bernoulli_cost e _).trans ?_
    have h1 : (19 / 20 : ℚ) = ((19 : ℕ) : ℚ) / ((20 : ℕ) : ℚ) := by norm_num
    have h2 := bitSize_natDiv_le 19 20
    rw [← h1] at h2
    have h3 := log2_le_self 19
    have h4 := log2_le_self 20
    exact_mod_cast Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) _)
  have hlen : ((v.cands d u).sort (· ≤ ·)).length ≤ n := by
    rw [Finset.length_sort]; exact (Finset.card_le_univ _).trans (by simp)
  have hcb : (Rand.condBernoulli ((v.cands d u).sort (· ≤ ·)) (weight d v) (v.resDeg d u) (formulaWork v)).cost e ≤
      (Kc * (n + 1) * (formulaWork v + 1) ^ (e + 1) : ℕ) := by
    refine (hKc _ _ _ _).trans ?_
    exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have hnb : (v.nbhds d u).card ≤ 2 ^ n := by
    unfold nbhds
    rw [Finset.card_powersetCard]
    exact (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by norm_num) ((Finset.card_le_univ _).trans (by simp)))
  have hun := DegSeq.uniform_cost_le' e _ hne hnb
  have h1 := Rand.mass_le_one (Rand.bernoulli (19 / 20))
  rw [Rand.mass, Rand.tsum_bool] at h1
  refine (add_le_add hb ?_).trans (le_of_eq (add_assoc _ _ _).symm)
  rw [Rand.tsum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hf : (Rand.bernoulli (19 / 20)).dist false ≤ 1 := le_trans le_self_add h1
  have ht : (Rand.bernoulli (19 / 20)).dist true ≤ 1 := le_trans le_add_self h1
  have t1 := mul_le_mul' hf hun
  have t2 := mul_le_mul' ht hcb
  rw [one_mul] at t1 t2
  calc _ ≤ ((4 * (n + 2) ^ (e + 1) : ℕ) : ℝ≥0∞) + ((Kc * (n + 1) * (formulaWork v + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) :=
        add_le_add t1 t2
    _ = _ := add_comm _ _

/-- The exponent `k` of the envelope `B̃ = B* · 3^k`. -/
noncomputable def envExp (u : Fin n) : ℕ := if Θ.mayFB d v u then ⌈Θ.Cenv * Dm d v⌉₊ else 0

theorem Btilde_eq (u : Fin n) : Θ.Btilde d v u = Θ.Bstar * 3 ^ envExp Θ d v u := by
  unfold Btilde envExp; split_ifs <;> simp

/-- **Cost of a formula step**, assembled: formula work, plus `K_s (B̃/δ · bits)^{K_s}` times the proposal, the
coins (at most `FBc` for FB-fallback children and `K_r (CS + 1)^{e+1}` otherwise) and `1`. -/
theorem formula_cost_le (e Ks Kr Kc : ℕ)
    (hKs : ∀ {ι : Type} (q : Rand ι) (coinFor : ι → Rand Bool) (Bt ε : ℚ) (c : ℝ≥0∞),
      q.mass = 1 → (∀ i, (coinFor i).mass = 1) → 2 ≤ Bt → 0 < ε → ε < 1 →
      ENNReal.ofReal Bt * (Rand.bind q coinFor).dist true ≤ ENNReal.ofReal (1 - ε) →
      (∀ i, q.dist i ≠ 0 → (coinFor i).cost e ≤ c) →
        (sarbfStep q coinFor Bt ε).cost e ≤
          Ks * (ENNReal.ofReal (Bt / ε) * ((Rand.bitSize Bt + Rand.bitSize ε : ℕ) : ℝ≥0∞)) ^ Ks * (q.cost e + c + 1))
    (hKr : ∀ (x : ℝ) (c : ℕ), (Rand.realCoin x c).cost e ≤ (Kr * (c + 1) ^ (e + 1) : ℕ))
    (hKc : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α → ℝ) (k c : ℕ),
      (Rand.condBernoulli l x k c).cost e ≤ (Kc * (l.length + 1) * (c + 1) ^ (e + 1) : ℕ))
    (hv : v.Consistent d) (hc : Θ.ExactConds n d v) (hU : 0 < Θ.Ureal d v)
    (hform : (Θ.nodeType d v).isFormula = true) (h : v.residual.Nonempty)
    (CS : ℕ) (hCS : ∀ S ∈ v.nbhds d (RegNode.exposed (Θ.rule d) v h),
      Θ.coinSize d (v.expose (RegNode.exposed (Θ.rule d) v h) S) ≤ CS) (hfw : formulaWork v ≤ CS)
    (FBc : ℝ≥0∞) (hFB : ∀ S ∈ v.nbhds d (RegNode.exposed (Θ.rule d) v h),
      Θ.nodeType d (v.expose (RegNode.exposed (Θ.rule d) v h) S) = .fbFallback →
        (resDS d (v.expose (RegNode.exposed (Θ.rule d) v h) S)).fbGraph.cost e ≤ FBc) :
    (Θ.stepProg d v).cost e ≤ (formulaWork v * (formulaWork v + 1) ^ e : ℕ) +
      Ks * (ENNReal.ofReal (Θ.Bstar * 3 ^ envExp Θ d v (RegNode.exposed (Θ.rule d) v h) * (2 * v.m ^ 2)) *
        ((Rand.bitSize Θ.Bstar + 2 * envExp Θ d v (RegNode.exposed (Θ.rule d) v h) + 2 * v.m ^ 2 + 3 : ℕ) : ℝ≥0∞)) ^ Ks *
        (((4 * 42 ^ (e + 1) : ℕ) : ℝ≥0∞) + ((Kc * (n + 1) * (formulaWork v + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) +
          ((4 * (n + 2) ^ (e + 1) : ℕ) : ℝ≥0∞) + (FBc + (Kr * (CS + 1) ^ (e + 1) : ℕ)) + 1) := by
  classical
  set u := RegNode.exposed (Θ.rule d) v h with hu
  have hstep := stepProg_cost_le Θ d v e Ks hKs hv hc hU hform h (FBc + (Kr * (CS + 1) ^ (e + 1) : ℕ))
    (fun S hS => coinFor_cost_le Θ d v e Kr hKr u S CS (hCS S hS) hfw FBc (hFB S hS))
  have hA : ENNReal.ofReal ((Θ.Btilde d v u : ℝ) / (slack v : ℝ)) ≤
      ENNReal.ofReal (Θ.Bstar * 3 ^ envExp Θ d v u * (2 * v.m ^ 2)) := by
    rw [Btilde_eq]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    unfold slack; push_cast; field_simp
  have hB : ((Rand.bitSize (Θ.Btilde d v u) + Rand.bitSize (slack v) : ℕ) : ℝ≥0∞) ≤
      ((Rand.bitSize Θ.Bstar + 2 * envExp Θ d v u + 2 * v.m ^ 2 + 3 : ℕ) : ℝ≥0∞) := by
    have h1 := bitSize_mul_three_pow Θ.Bstar (envExp Θ d v u)
    have h2 := bitSize_slack v
    rw [← Btilde_eq] at h1
    exact_mod_cast (by omega : Rand.bitSize (Θ.Btilde d v u) + Rand.bitSize (slack v) ≤
      Rand.bitSize Θ.Bstar + 2 * envExp Θ d v u + 2 * v.m ^ 2 + 3)
  have hQ : (proposal d v u).cost e ≤ ((4 * 42 ^ (e + 1) : ℕ) : ℝ≥0∞) +
      ((Kc * (n + 1) * (formulaWork v + 1) ^ (e + 1) : ℕ) : ℝ≥0∞) + ((4 * (n + 2) ^ (e + 1) : ℕ) : ℝ≥0∞) := by
    have hcover := (RegNode.completions_partition d (Θ.rule d) v h).2
    obtain ⟨hiff, -⟩ := formula_conds Θ d v hform hc
    have hcard : 0 < (v.completions d).card := hiff.2 hU
    have hnb : (v.nbhds d u).Nonempty := by
      have hch : RegNode.children d (Θ.rule d) v = (v.nbhds d u).image (v.expose u) := by
        unfold RegNode.children; rw [dif_pos h]
      obtain ⟨G, hG⟩ := Finset.card_pos.1 hcard
      rw [hcover, hch] at hG
      obtain ⟨c, hc', -⟩ := Finset.mem_biUnion.1 hG
      obtain ⟨S, hS, -⟩ := Finset.mem_image.1 hc'
      exact ⟨S, hS⟩
    exact proposal_cost_le d v e Kc hKc u hnb
  refine hstep.trans (add_le_add le_rfl (mul_le_mul' (mul_le_mul' le_rfl
    (pow_le_pow_left' (mul_le_mul' hA hB) Ks)) (add_le_add (add_le_add hQ le_rfl) le_rfl)))

end NodeCost

end RegularSampling
