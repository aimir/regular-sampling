/-
  Certified numerics: the biases of the conditional-Bernoulli coins and the rounding into coin approximations.

  * Multiset versions of the log-error bounds for products, sums and elementary symmetric polynomials;
  * `cbias_lerr`: the bias `x(a) e_{k−1}(rest)/e_k(a :: rest)` moves by at most `2kδ` in log-error when every weight
    moves by at most `δ`; it is invariant under scaling all weights (`cbias_smul`);
  * `round_approx`: rounding `2^j N/D` gives an integer within `1` of `2^j b` when `lerr (N/D) b ≤ 2^{−j−3}`, `b ≤ 1`.
-/
import RegularSampling.Analysis.LogErr

namespace RegularSampling.Num

open Multiset

variable {ι : Type*}

theorem lerr_mprod (t : Multiset ι) (f g : ι → ℝ) (hf : ∀ i ∈ t, 0 < f i) (hg : ∀ i ∈ t, 0 < g i) (δ : ℝ)
    (h : ∀ i ∈ t, lerr (f i) (g i) ≤ δ) : lerr (t.map f).prod (t.map g).prod ≤ t.card * δ := by
  induction t using Multiset.induction_on with
  | empty => simp [lerr_self]
  | cons a t ih =>
    simp only [map_cons, prod_cons, card_cons]
    have hfa := hf a (mem_cons_self _ _)
    have hga := hg a (mem_cons_self _ _)
    have hft : ∀ i ∈ t, 0 < f i := fun i hi => hf i (mem_cons_of_mem hi)
    have hgt : ∀ i ∈ t, 0 < g i := fun i hi => hg i (mem_cons_of_mem hi)
    have hpf : 0 < (t.map f).prod := Multiset.prod_pos fun x hx => by
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx; exact hft i hi
    have hpg : 0 < (t.map g).prod := Multiset.prod_pos fun x hx => by
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx; exact hgt i hi
    refine (lerr_mul hfa hga hpf hpg).trans ?_
    have := ih hft hgt (fun i hi => h i (mem_cons_of_mem hi))
    have ha := h a (mem_cons_self _ _)
    push_cast
    linarith

theorem lerr_msum {κ : Type*} (S : Multiset κ) (hS : S ≠ 0) (F G : κ → ℝ) (hF : ∀ i ∈ S, 0 < F i)
    (hG : ∀ i ∈ S, 0 < G i) (δ : ℝ) (h : ∀ i ∈ S, lerr (F i) (G i) ≤ δ) :
    lerr (S.map F).sum (S.map G).sum ≤ δ := by
  classical
  obtain ⟨i0, hi0⟩ := Multiset.exists_mem_of_ne_zero hS
  have hpos : ∀ (H : κ → ℝ), (∀ i ∈ S, 0 < H i) → 0 < (S.map H).sum := fun H hH =>
    lt_of_lt_of_le (hH i0 hi0) (by
      rw [← Multiset.cons_erase hi0, map_cons, sum_cons]
      have : 0 ≤ ((S.erase i0).map H).sum := Multiset.sum_nonneg fun x hx => by
        obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx; exact (hH i (Multiset.mem_of_mem_erase hi)).le
      linarith)
  refine lerr_of_le_exp_mul (hpos F hF) (hpos G hG) ?_ ?_
  · rw [← Multiset.sum_map_mul_left]
    exact Multiset.sum_map_le_sum_map _ _ fun i hi => le_exp_mul_of_lerr (hF i hi) (hG i hi) (h i hi)
  · rw [← Multiset.sum_map_mul_left]
    exact Multiset.sum_map_le_sum_map _ _ fun i hi =>
      le_exp_mul_of_lerr (δ := δ) (hG i hi) (hF i hi) (by rw [lerr_comm]; exact h i hi)

theorem powersetCard_ne_zero (s : Multiset ι) {k : ℕ} (hk : k ≤ card s) : powersetCard k s ≠ 0 := by
  intro h
  have := congrArg card h
  rw [card_powersetCard, card_zero] at this
  exact (Nat.choose_pos hk).ne' this

theorem esymm_map_eq (s : Multiset ι) (f : ι → ℝ) (k : ℕ) :
    (s.map f).esymm k = ((powersetCard k s).map fun t => (t.map f).prod).sum := by
  unfold Multiset.esymm
  rw [powersetCard_map, map_map]; rfl

theorem mesymm_pos (s : Multiset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) (k : ℕ) (hk : k ≤ card s) :
    0 < (s.map f).esymm k := by
  classical
  rw [esymm_map_eq]
  obtain ⟨t0, ht0⟩ := Multiset.exists_mem_of_ne_zero (powersetCard_ne_zero s hk)
  have hprod : ∀ t ∈ powersetCard k s, 0 < (t.map f).prod := fun t ht => Multiset.prod_pos fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
    exact hf i (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hi)
  rw [← Multiset.cons_erase ht0, map_cons, sum_cons]
  have : 0 ≤ (((powersetCard k s).erase t0).map fun t => (t.map f).prod).sum := Multiset.sum_nonneg fun x hx => by
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx; exact (hprod t (Multiset.mem_of_mem_erase ht)).le
  linarith [hprod t0 ht0]

/-- **Elementary symmetric polynomials (multisets).** -/
theorem lerr_mesymm (s : Multiset ι) (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) (hg : ∀ i ∈ s, 0 < g i) (δ : ℝ)
    (h : ∀ i ∈ s, lerr (f i) (g i) ≤ δ) (k : ℕ) (hk : k ≤ card s) :
    lerr ((s.map f).esymm k) ((s.map g).esymm k) ≤ k * δ := by
  rw [esymm_map_eq, esymm_map_eq]
  refine lerr_msum _ (powersetCard_ne_zero s hk) _ _ (fun t ht => ?_) (fun t ht => ?_) _ fun t ht => ?_
  · exact Multiset.prod_pos fun x hx => by
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
      exact hf i (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hi)
  · exact Multiset.prod_pos fun x hx => by
      obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
      exact hg i (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hi)
  · have hsub := (Multiset.mem_powersetCard.1 ht).1
    have hcard := (Multiset.mem_powersetCard.1 ht).2
    have := lerr_mprod t f g (fun i hi => hf i (Multiset.mem_of_le hsub hi))
      (fun i hi => hg i (Multiset.mem_of_le hsub hi)) δ (fun i hi => h i (Multiset.mem_of_le hsub hi))
    rwa [hcard] at this

/-- Scaling the weights. -/
theorem esymm_smul (s : Multiset ι) (f : ι → ℝ) (c : ℝ) (k : ℕ) :
    (s.map fun i => c * f i).esymm k = c ^ k * (s.map f).esymm k := by
  rw [esymm_map_eq, esymm_map_eq, ← Multiset.sum_map_mul_left]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun t ht => ?_)
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, (Multiset.mem_powersetCard.1 ht).2]

/-! ### The bias of a conditional-Bernoulli coin -/

/-- The bias `x(a) e_{k−1}(rest)/e_k(a :: rest)`. -/
noncomputable def cbias (x : ι → ℝ) (a : ι) (rest : Multiset ι) (k : ℕ) : ℝ :=
  x a * (rest.map x).esymm (k - 1) / ((a ::ₘ rest).map x).esymm k

theorem cbias_smul (x : ι → ℝ) (c : ℝ) (hc : 0 < c) (a : ι) (rest : Multiset ι) (k : ℕ) (hk : 1 ≤ k) :
    cbias (fun i => c * x i) a rest k = cbias x a rest k := by
  unfold cbias
  rw [esymm_smul, esymm_smul]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [pow_succ]
  have hc' : c ≠ 0 := hc.ne'
  by_cases h0 : ((a ::ₘ rest).map x).esymm (k' + 1) = 0
  · rw [h0]; simp
  · field_simp

/-- **The bias's log-error.** -/
theorem cbias_lerr (x x' : ι → ℝ) (a : ι) (rest : Multiset ι) (hx : ∀ i ∈ a ::ₘ rest, 0 < x i)
    (hx' : ∀ i ∈ a ::ₘ rest, 0 < x' i) (δ : ℝ) (h : ∀ i ∈ a ::ₘ rest, lerr (x' i) (x i) ≤ δ) (k : ℕ)
    (hk1 : 1 ≤ k) (hk : k ≤ card rest + 1) :
    lerr (cbias x' a rest k) (cbias x a rest k) ≤ 2 * k * δ := by
  have hδ : 0 ≤ δ := (lerr_nonneg _ _).trans (h a (mem_cons_self _ _))
  have hr : ∀ i ∈ rest, i ∈ a ::ₘ rest := fun i hi => mem_cons_of_mem hi
  have hk' : k - 1 ≤ card rest := by omega
  have hkc : k ≤ card (a ::ₘ rest) := by rw [card_cons]; exact hk
  have e1 := lerr_mesymm rest x' x (fun i hi => hx' i (hr i hi)) (fun i hi => hx i (hr i hi)) δ
    (fun i hi => h i (hr i hi)) (k - 1) hk'
  have e2 := lerr_mesymm (a ::ₘ rest) x' x hx' hx δ h k hkc
  have p1 := mesymm_pos rest x' (fun i hi => hx' i (hr i hi)) (k - 1) hk'
  have p2 := mesymm_pos rest x (fun i hi => hx i (hr i hi)) (k - 1) hk'
  have p3 := mesymm_pos (a ::ₘ rest) x' hx' k hkc
  have p4 := mesymm_pos (a ::ₘ rest) x hx k hkc
  have ha := h a (mem_cons_self _ _)
  unfold cbias
  refine (lerr_div (mul_pos (hx' a (mem_cons_self _ _)) p1) (mul_pos (hx a (mem_cons_self _ _)) p2) p3 p4).trans ?_
  refine (add_le_add (lerr_mul (hx' a (mem_cons_self _ _)) (hx a (mem_cons_self _ _)) p1 p2) e2).trans ?_
  have hk1' : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
  rw [hk1'] at e1
  nlinarith

/-! ### Rounding -/

/-- **Rounding a relative approximation.** -/
theorem round_approx {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) {Nm Dn : ℕ} (hD : 0 < Dn) (hN : 0 < Nm) (j : ℕ)
    (h : lerr ((Nm : ℝ) / Dn) b ≤ (1 / 2) ^ (j + 3)) :
    |(((2 ^ (j + 1) * Nm + Dn) / (2 * Dn) : ℕ) : ℝ) - 2 ^ j * b| ≤ 1 := by
  have hDr : (0 : ℝ) < Dn := by exact_mod_cast hD
  have hNr : (0 : ℝ) < Nm := by exact_mod_cast hN
  have hη : (1 / 2 : ℝ) ^ (j + 3) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 := abs_sub_le_of_lerr (div_pos hNr hDr) hb0 h hη
  -- `|2^j N/D − 2^j b| ≤ 1/4`
  have h2 : |2 ^ j * ((Nm : ℝ) / Dn) - 2 ^ j * b| ≤ 1 / 4 := by
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)]
    have e : (2 : ℝ) ^ j * (2 * (1 / 2) ^ (j + 3) * b) = b / 4 := by
      rw [pow_add, one_div_pow, one_div_pow]; field_simp; ring
    calc 2 ^ j * |(Nm : ℝ) / Dn - b| ≤ 2 ^ j * (2 * (1 / 2) ^ (j + 3) * b) := by gcongr
      _ = b / 4 := e
      _ ≤ 1 / 4 := by linarith
  -- the rounding
  set q := (2 ^ (j + 1) * Nm + Dn) / (2 * Dn)
  have hq1 : (q : ℝ) * (2 * Dn) ≤ 2 ^ (j + 1) * Nm + Dn := by
    have := Nat.div_mul_le_self (2 ^ (j + 1) * Nm + Dn) (2 * Dn)
    exact_mod_cast this
  have hq2 : (2 ^ (j + 1) * Nm + Dn : ℝ) < ((q : ℝ) + 1) * (2 * Dn) := by
    have := Nat.lt_div_mul_add (a := 2 ^ (j + 1) * Nm + Dn) (b := 2 * Dn) (by omega)
    have h' : ((2 ^ (j + 1) * Nm + Dn : ℕ) : ℝ) < ((q * (2 * Dn) + 2 * Dn : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'; linarith
  have hr : |(q : ℝ) - 2 ^ j * ((Nm : ℝ) / Dn)| ≤ 1 / 2 := by
    have h2D : (0 : ℝ) < 2 * Dn := by positivity
    have hY : 2 ^ j * ((Nm : ℝ) / Dn) * (2 * Dn) = 2 ^ (j + 1) * Nm := by
      rw [pow_succ]; field_simp
    have hq2' : (2 : ℝ) ^ (j + 1) * Nm - q * (2 * Dn) < Dn := by nlinarith
    have hq1' : (q : ℝ) * (2 * Dn) - 2 ^ (j + 1) * Nm ≤ Dn := by linarith
    rw [abs_le]; constructor
    · have : (2 ^ j * ((Nm : ℝ) / Dn) - q) * (2 * Dn) < 1 / 2 * (2 * Dn) := by
        rw [sub_mul, hY]; linarith
      have := lt_of_mul_lt_mul_right this h2D.le
      linarith
    · have : ((q : ℝ) - 2 ^ j * ((Nm : ℝ) / Dn)) * (2 * Dn) ≤ 1 / 2 * (2 * Dn) := by
        rw [sub_mul, hY]; linarith
      exact le_of_mul_le_mul_right this h2D
  calc |(q : ℝ) - 2 ^ j * b| ≤ |(q : ℝ) - 2 ^ j * ((Nm : ℝ) / Dn)| + |2 ^ j * ((Nm : ℝ) / Dn) - 2 ^ j * b| :=
        abs_sub_le _ _ _
    _ ≤ 1 / 2 + 1 / 4 := add_le_add hr h2
    _ ≤ 1 := by norm_num

end RegularSampling.Num
