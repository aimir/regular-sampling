/-
  Certified numerics: the coin approximations of the conditional-Bernoulli steps.

  For integer weights `x`, `cbA x a rest k j` rounds `2^j · x(a) e_{k−1}(rest)/e_k(a :: rest)`. With the weights
  `aW` of the β* algorithm at precision `p = j + m + 6`, it is within `1` of `2^j` times the exact bias with weights
  `e^{β*}` (`cbA_spec`), as the approximate coins of `RSApprox` require.
-/
import RegularSampling.Analysis.WeightApx
import RegularSampling.Analysis.CBias

namespace RegularSampling.Num

open Multiset IM IM.BetaIter

attribute [local irreducible] bQ bN bX bA bT

/-! ### Elementary symmetric polynomials -/

theorem esymm_cast {ι : Type*} (s : Multiset ι) (f : ι → ℕ) (k : ℕ) :
    (((s.map f).esymm k : ℕ) : ℝ) = (s.map fun i => (f i : ℝ)).esymm k := by
  unfold Multiset.esymm
  rw [powersetCard_map, powersetCard_map, map_map, map_map, Nat.cast_multiset_sum, map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t _ => ?_)
  simp [Function.comp_def, Nat.cast_multiset_prod, Multiset.map_map]

theorem esymm_cons {R : Type*} [CommSemiring R] (a : R) (s : Multiset R) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  unfold Multiset.esymm
  rw [powersetCard_cons, map_add, sum_add, map_map]
  congr 1
  rw [← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t _ => ?_)
  simp

theorem cbias_le_one {ι : Type*} (x : ι → ℝ) (a : ι) (rest : Multiset ι) (hx : ∀ i ∈ a ::ₘ rest, 0 < x i) (k : ℕ)
    (hk1 : 1 ≤ k) (hk : k ≤ card rest + 1) : cbias x a rest k ≤ 1 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  unfold cbias
  simp only [Nat.add_sub_cancel, map_cons]
  rw [esymm_cons]
  have hr : ∀ i ∈ rest, 0 < x i := fun i hi => hx i (mem_cons_of_mem hi)
  have h1 : 0 ≤ (rest.map x).esymm (k' + 1) := by
    rw [esymm_map_eq]
    exact Multiset.sum_nonneg fun z hz => by
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hz
      exact (Multiset.prod_pos fun w hw => by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hw
        exact hr i (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hi)).le
  have h2 : 0 < x a * (rest.map x).esymm k' :=
    mul_pos (hx a (mem_cons_self _ _)) (mesymm_pos rest x hr k' (by omega))
  rw [div_le_one (by linarith)]
  linarith

theorem cbias_pos {ι : Type*} (x : ι → ℝ) (a : ι) (rest : Multiset ι) (hx : ∀ i ∈ a ::ₘ rest, 0 < x i) (k : ℕ)
    (hk1 : 1 ≤ k) (hk : k ≤ card rest + 1) : 0 < cbias x a rest k := by
  have hr : ∀ i ∈ rest, 0 < x i := fun i hi => hx i (mem_cons_of_mem hi)
  unfold cbias
  exact div_pos (mul_pos (hx a (mem_cons_self _ _)) (mesymm_pos rest x hr (k - 1) (by omega)))
    (mesymm_pos (a ::ₘ rest) x hx k (by rw [card_cons]; omega))

/-! ### The approximation -/

variable {m : ℕ}

/-- The rounded coin approximation from integer weights. -/
def cbA (x : Fin m → ℕ) (a : Fin m) (rest : List (Fin m)) (k j : ℕ) : ℕ :=
  (2 ^ (j + 1) * (x a * ((rest : Multiset (Fin m)).map x).esymm (k - 1)) +
      (((a :: rest : List (Fin m)) : Multiset (Fin m)).map x).esymm k) /
    (2 * (((a :: rest : List (Fin m)) : Multiset (Fin m)).map x).esymm k)

/-- The precision used for step `j`. -/
def cbP (m j : ℕ) : ℕ := j + m + 6

theorem four_mul_le (k m : ℕ) (hkm : k ≤ m) : (4 * k : ℝ) * (1 / 2) ^ (m + 3) ≤ 1 / 2 := by
  have h1 : (k : ℝ) < 2 ^ m := by
    have : k < 2 ^ m := lt_of_le_of_lt hkm (Nat.lt_two_pow_self)
    exact_mod_cast this
  rw [pow_add, one_div_pow, one_div_pow]
  have : (0 : ℝ) < 2 ^ m := by positivity
  field_simp
  nlinarith

/-- **The coin approximations of the conditional-Bernoulli steps.** -/
theorem cbA_spec {C : ℝ} {y : Fin m → ℕ} (hm : 3 ≤ m) (ht : Tame C y) {c₀ : ℕ} (hC : C + 2 ≤ c₀) (j : ℕ)
    (a : Fin m) (rest : List (Fin m)) (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ rest.length + 1) (hkm : k ≤ m) :
    |(cbA (aW (bP c₀ m (cbP m j)) (iterT (bP c₀ m (cbP m j)) y (bT c₀ m (cbP m j) + 1))) a rest k j : ℝ) -
      2 ^ j * cbias (fun i => Real.exp (betaStar y i)) a (rest : Multiset (Fin m)) k| ≤ 1 := by
  set p := cbP m j
  set P := bP c₀ m p
  set uu := iterT P y (bT c₀ m p + 1)
  set x : Fin m → ℕ := aW P uu
  have hN1 : 1 ≤ P.N := by show 1 ≤ bN c₀ m p; unfold bN; omega
  have hxpos : ∀ i, 0 < x i := fun i => expFix_pos _ _ _ hN1
  have hbpos : 0 < bW P := expFix_pos _ _ _ hN1
  have hbr : (0 : ℝ) < bW P := by exact_mod_cast hbpos
  set w : Fin m → ℝ := fun i => Real.exp (betaStar y i)
  set xr : Fin m → ℝ := fun i => (x i : ℝ)
  set xs : Fin m → ℝ := fun i => (x i : ℝ) / bW P
  have hcard : card (rest : Multiset (Fin m)) = rest.length := Multiset.coe_card rest
  have hk' : k ≤ card (rest : Multiset (Fin m)) + 1 := by rw [hcard]; exact hk
  -- the weights
  have hw : ∀ i, lerr (xs i) (w i) ≤ 2 * (1 / 2) ^ p := fun i => weightApx hm ht hC p i
  have hxs : ∀ i ∈ a ::ₘ (rest : Multiset (Fin m)), 0 < xs i := fun i _ =>
    div_pos (by exact_mod_cast hxpos i) hbr
  have hwp : ∀ i ∈ a ::ₘ (rest : Multiset (Fin m)), 0 < w i := fun i _ => Real.exp_pos _
  have hl := cbias_lerr w xs a rest hwp hxs (2 * (1 / 2) ^ p) (fun i _ => hw i) k hk1 hk'
  -- scaling
  have hsc : cbias xr a rest k = cbias xs a rest k := by
    have : xr = fun i => (bW P : ℝ) * xs i := by
      funext i; simp only [xr, xs]; field_simp
    rw [this, cbias_smul _ _ hbr a _ k hk1]
  -- the rounded quotient
  have hNm : 0 < x a * ((rest : Multiset (Fin m)).map x).esymm (k - 1) := by
    refine Nat.mul_pos (hxpos a) ?_
    have := mesymm_pos (rest : Multiset (Fin m)) xr (fun i _ => by show (0 : ℝ) < (x i : ℝ); exact_mod_cast hxpos i) (k - 1) (by omega)
    rw [← esymm_cast] at this
    exact_mod_cast this
  have hDn : 0 < (((a :: rest : List (Fin m)) : Multiset (Fin m)).map x).esymm k := by
    have := mesymm_pos (a ::ₘ (rest : Multiset (Fin m))) xr (fun i _ => by show (0 : ℝ) < (x i : ℝ); exact_mod_cast hxpos i) k
      (by rw [card_cons]; exact hk')
    rw [← esymm_cast] at this
    exact_mod_cast this
  have hq : ((x a * ((rest : Multiset (Fin m)).map x).esymm (k - 1) : ℕ) : ℝ) /
      ((((a :: rest : List (Fin m)) : Multiset (Fin m)).map x).esymm k : ℕ) = cbias xr a rest k := by
    unfold cbias
    push_cast
    rw [esymm_cast, ← Multiset.cons_coe, esymm_cast]
  have hbias0 := cbias_pos w a rest hwp k hk1 hk'
  have hbias1 := cbias_le_one w a rest hwp k hk1 hk'
  have hlt : lerr (((x a * ((rest : Multiset (Fin m)).map x).esymm (k - 1) : ℕ) : ℝ) /
      ((((a :: rest : List (Fin m)) : Multiset (Fin m)).map x).esymm k : ℕ)) (cbias w a rest k) ≤
      (1 / 2) ^ (j + 3) := by
    rw [hq, hsc]
    refine hl.trans ?_
    have h4 := four_mul_le k m hkm
    have hkr : (k : ℝ) ≤ m := by exact_mod_cast hkm
    have e : (2 : ℝ) * k * (2 * (1 / 2) ^ p) = (4 * k) * (1 / 2) ^ (m + 3) * (1 / 2) ^ (j + 3) := by
      simp only [p, cbP]
      rw [show j + m + 6 = (m + 3) + (j + 3) by ring, pow_add]; ring
    rw [e]
    have : (0 : ℝ) ≤ (1 / 2) ^ (j + 3) := by positivity
    nlinarith
  have := round_approx hbias0 hbias1 hDn hNm j hlt
  exact this

end RegularSampling.Num
