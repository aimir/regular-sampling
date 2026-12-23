/-
  Chernoff bounds for a uniformly random `r`-subset `S` of a finite set `U` (sampling without replacement), in
  counting form, for `X = |S ∩ T|` with `T ⊆ U` and mean `μ = (r/|U|)|T|`. The moment generating function obeys
  `E e^{φX} ≤ (1 + (r/|U|)(e^φ − 1))^{|T|}` for `φ ≥ 0` (Hoeffding's comparison with sampling with replacement,
  here by `P(A ⊆ S) = (r)_a/(|U|)_a ≤ (r/|U|)^a`); the lower tail uses the complement `U \ S`. This gives the
  Poisson-rate tails `e^{−μ h(θ)}`, `h(θ) = θ log θ − θ + 1`, and the deviation bounds `e^{−t²μ/3}` used by HYP
  (full_proof.md IV.1).
-/
import Mathlib

namespace RegularSampling.Hypergeom

open Finset

/-- `r^{(a)} u^a ≤ u^{(a)} r^a` for `r ≤ u` (falling factorials). -/
theorem descFactorial_mul_pow_le {r u : ℕ} (hru : r ≤ u) (a : ℕ) :
    r.descFactorial a * u ^ a ≤ u.descFactorial a * r ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    have h : (r - a) * u ≤ (u - a) * r := by
      rcases le_or_gt a r with h | h
      · have : (r - a) * u + a * u = r * u := by rw [← add_mul, Nat.sub_add_cancel h]
        have : (u - a) * r + a * r = u * r := by rw [← add_mul, Nat.sub_add_cancel (h.trans hru)]
        have : a * r ≤ a * u := Nat.mul_le_mul_left a hru
        nlinarith
      · rw [Nat.sub_eq_zero_of_le h.le]; simp
    calc (r - a) * r.descFactorial a * (u ^ a * u) = (r.descFactorial a * u ^ a) * ((r - a) * u) := by ring
      _ ≤ (u.descFactorial a * r ^ a) * ((u - a) * r) := Nat.mul_le_mul ih h
      _ = (u - a) * u.descFactorial a * (r ^ a * r) := by ring

/-- `C(u − a, r − a) · u^a ≤ C(u, r) · r^a` for `a ≤ r ≤ u`. -/
theorem choose_sub_le {u r a : ℕ} (har : a ≤ r) (hru : r ≤ u) :
    (u - a).choose (r - a) * u ^ a ≤ u.choose r * r ^ a := by
  have h1 := Nat.choose_mul (n := u) (k := r) (s := a) har
  -- `C(u,r) C(r,a) = C(u,a) C(u−a, r−a)`
  have h2 := descFactorial_mul_pow_le hru a
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h2
  have hpos : 0 < u.choose a := Nat.choose_pos (har.trans hru)
  have hfa : 0 < a.factorial := Nat.factorial_pos a
  -- multiply the target by `C(u,a) a!`
  have key : ((u - a).choose (r - a) * u ^ a) * (u.choose a * a.factorial) ≤
      (u.choose r * r ^ a) * (u.choose a * a.factorial) := by
    calc ((u - a).choose (r - a) * u ^ a) * (u.choose a * a.factorial)
        = (u.choose a * (u - a).choose (r - a)) * (a.factorial * u ^ a) := by ring
      _ = (u.choose r * r.choose a) * (a.factorial * u ^ a) := by rw [h1]
      _ = u.choose r * (a.factorial * r.choose a * u ^ a) := by ring
      _ ≤ u.choose r * (a.factorial * u.choose a * r ^ a) := Nat.mul_le_mul_left _ h2
      _ = (u.choose r * r ^ a) * (u.choose a * a.factorial) := by ring
  exact Nat.le_of_mul_le_mul_right key (Nat.mul_pos hpos hfa)

variable {α : Type*} [DecidableEq α]

/-- The number of `r`-subsets of `U` containing `A ⊆ U` (`|A| ≤ r`). -/
theorem card_supsets (U A : Finset α) (hA : A ⊆ U) {r : ℕ} (har : A.card ≤ r) :
    ((U.powersetCard r).filter fun S => A ⊆ S).card = (U \ A).card.choose (r - A.card) := by
  rw [← card_powersetCard]
  refine card_nbij' (fun S => S \ A) (fun T => T ∪ A) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS ⊢
    obtain ⟨⟨hSU, hSc⟩, hAS⟩ := hS
    refine ⟨sdiff_subset_sdiff hSU subset_rfl, ?_⟩
    rw [card_sdiff_of_subset hAS, hSc]
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powersetCard] at hT ⊢
    obtain ⟨hTU, hTc⟩ := hT
    have hd : Disjoint T A := disjoint_of_subset_left hTU disjoint_sdiff_self_left
    refine ⟨⟨union_subset (hTU.trans sdiff_subset) hA, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hd, hTc]; omega
  · intro S hS
    simp only [mem_coe, mem_filter] at hS
    exact sdiff_union_of_subset hS.2
  · intro T hT
    simp only [mem_coe, mem_powersetCard] at hT
    have hd : Disjoint T A := disjoint_of_subset_left hT.1 disjoint_sdiff_self_left
    exact union_sdiff_cancel_right hd

theorem card_supsets_zero (U A : Finset α) {r : ℕ} (har : r < A.card) :
    ((U.powersetCard r).filter fun S => A ⊆ S).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro S hS hAS
  have := card_le_card hAS; rw [(mem_powersetCard.1 hS).2] at this; omega

/-- **The MGF bound for a uniform `r`-subset**: `Σ_S e^{φ|S ∩ T|} ≤ C(u, r) (1 + (r/u)(e^φ − 1))^{|T|}` for
`φ ≥ 0`, `T ⊆ U`. -/
theorem sum_exp_le (U T : Finset α) (hT : T ⊆ U) (r : ℕ) (hru : r ≤ U.card) (φ : ℝ) (hφ : 0 ≤ φ) :
    ∑ S ∈ U.powersetCard r, Real.exp (φ * (S ∩ T).card) ≤
      (U.card.choose r : ℝ) * (1 + (r / U.card) * (Real.exp φ - 1)) ^ T.card := by
  set x := Real.exp φ - 1 with hx
  have hx0 : 0 ≤ x := by rw [hx]; linarith [Real.add_one_le_exp φ]
  have hexp : ∀ S : Finset α, Real.exp (φ * (S ∩ T).card) = ∑ A ∈ (S ∩ T).powerset, x ^ A.card := by
    intro S
    have := sum_pow_mul_eq_add_pow x (1 : ℝ) (S ∩ T)
    simp only [one_pow, mul_one] at this
    rw [this, hx, sub_add_cancel, ← Real.exp_natCast_mul, mul_comm]
  simp_rw [hexp]
  -- swap the sums
  have hswap : ∑ S ∈ U.powersetCard r, ∑ A ∈ (S ∩ T).powerset, x ^ A.card =
      ∑ A ∈ T.powerset, x ^ A.card * (((U.powersetCard r).filter fun S => A ⊆ S).card : ℝ) := by
    rw [sum_comm' (t' := T.powerset) (s' := fun A => (U.powersetCard r).filter fun S => A ⊆ S)]
    · refine sum_congr rfl fun A _ => ?_
      rw [sum_const, nsmul_eq_mul, mul_comm]
    · intro S A
      simp only [mem_powerset, mem_filter, subset_inter_iff]
      tauto
  rw [hswap]
  rcases Nat.eq_zero_or_pos U.card with hU0 | hUpos
  · -- `U` empty
    have hT0 : T.card = 0 := Nat.eq_zero_of_le_zero (hU0 ▸ card_le_card hT)
    rw [card_eq_zero.1 hT0]
    simp
  have hUr : (0 : ℝ) < U.card := by exact_mod_cast hUpos
  calc ∑ A ∈ T.powerset, x ^ A.card * (((U.powersetCard r).filter fun S => A ⊆ S).card : ℝ)
      ≤ ∑ A ∈ T.powerset, x ^ A.card * ((U.card.choose r : ℝ) * (r / U.card) ^ A.card) := by
        refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_left ?_ (pow_nonneg hx0 _)
        have hAU : A ⊆ U := (mem_powerset.1 hA).trans hT
        rcases le_or_gt A.card r with har | har
        · rw [card_supsets U A hAU har, card_sdiff_of_subset hAU]
          have := choose_sub_le (u := U.card) (r := r) (a := A.card) har hru
          have h' : (((U.card - A.card).choose (r - A.card) : ℕ) : ℝ) * (U.card : ℝ) ^ A.card ≤
              ((U.card.choose r : ℕ) : ℝ) * (r : ℝ) ^ A.card := by exact_mod_cast this
          rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]
          exact h'
        · rw [card_supsets_zero U A har, Nat.cast_zero]; positivity
    _ = (U.card.choose r : ℝ) * (1 + (r / U.card) * x) ^ T.card := by
        rw [add_comm (1 : ℝ), ← sum_pow_mul_eq_add_pow ((r / U.card : ℝ) * x) 1 T, mul_sum]
        refine sum_congr rfl fun A _ => ?_
        rw [one_pow, mul_one, mul_pow]; ring

theorem one_add_pow_le_exp {y : ℝ} (hy : -1 ≤ y) (n : ℕ) : (1 + y) ^ n ≤ Real.exp (n * y) := by
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) n

/-- **Upper tail** (Chernoff, any `φ ≥ 0`), `μ = (r/u)|T|`. -/
theorem upper_tail (U T : Finset α) (hT : T ⊆ U) (r : ℕ) (hru : r ≤ U.card) (hU : 0 < U.card) (φ a : ℝ)
    (hφ : 0 ≤ φ) :
    (((U.powersetCard r).filter fun S => a ≤ ((S ∩ T).card : ℝ)).card : ℝ) ≤
      (U.card.choose r : ℝ) * Real.exp (-(φ * a) + (r / U.card * T.card) * (Real.exp φ - 1)) := by
  have hmgf := sum_exp_le U T hT r hru φ hφ
  have hmk : (((U.powersetCard r).filter fun S => a ≤ ((S ∩ T).card : ℝ)).card : ℝ) * Real.exp (φ * a) ≤
      ∑ S ∈ U.powersetCard r, Real.exp (φ * (S ∩ T).card) := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc ∑ _S ∈ (U.powersetCard r).filter fun S => a ≤ ((S ∩ T).card : ℝ), Real.exp (φ * a)
        ≤ ∑ S ∈ (U.powersetCard r).filter fun S => a ≤ ((S ∩ T).card : ℝ), Real.exp (φ * (S ∩ T).card) :=
          sum_le_sum fun S hS => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mem_filter.1 hS).2 hφ)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have hp0 : 0 ≤ (r : ℝ) / U.card := by positivity
  have hx0 : 0 ≤ Real.exp φ - 1 := by linarith [Real.add_one_le_exp φ]
  have hpow := one_add_pow_le_exp (y := (r : ℝ) / U.card * (Real.exp φ - 1)) (by nlinarith) T.card
  have hC : (0 : ℝ) ≤ U.card.choose r := by positivity
  have h1 := hmk.trans (hmgf.trans (mul_le_mul_of_nonneg_left hpow hC))
  rw [← le_div_iff₀ (Real.exp_pos _)] at h1
  refine h1.trans (le_of_eq ?_)
  rw [mul_div_assoc, ← Real.exp_sub]; congr 1; ring

/-- **Lower tail** (Chernoff, any `φ ≥ 0`), via the complement `U \ S`, a uniform `(u − r)`-subset. -/
theorem lower_tail (U T : Finset α) (hT : T ⊆ U) (r : ℕ) (hru : r ≤ U.card) (hU : 0 < U.card) (φ a : ℝ)
    (hφ : 0 ≤ φ) :
    (((U.powersetCard r).filter fun S => ((S ∩ T).card : ℝ) ≤ a).card : ℝ) ≤
      (U.card.choose r : ℝ) * Real.exp (φ * a + (r / U.card * T.card) * (Real.exp (-φ) - 1)) := by
  have hcard : ((U.powersetCard r).filter fun S => ((S ∩ T).card : ℝ) ≤ a).card =
      ((U.powersetCard (U.card - r)).filter fun S => (T.card : ℝ) - a ≤ ((S ∩ T).card : ℝ)).card := by
    have key : ∀ S ⊆ U, ((U \ S) ∩ T).card + (S ∩ T).card = T.card := by
      intro S _
      have e : (U \ S) ∩ T = T \ S := by
        ext i; simp only [mem_inter, mem_sdiff]
        constructor
        · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
        · rintro ⟨h', h⟩; exact ⟨⟨hT h', h⟩, h'⟩
      rw [e, inter_comm S T]
      exact card_sdiff_add_card_inter T S
    refine card_nbij' (fun S => U \ S) (fun S => U \ S) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_coe, mem_filter, mem_powersetCard] at hS ⊢
      obtain ⟨⟨hSU, hSc⟩, ha⟩ := hS
      refine ⟨⟨sdiff_subset, by rw [card_sdiff_of_subset hSU, hSc]⟩, ?_⟩
      have := key S hSU
      have : (((U \ S) ∩ T).card : ℝ) = T.card - (S ∩ T).card := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast this
      linarith
    · intro S hS
      simp only [mem_coe, mem_filter, mem_powersetCard] at hS ⊢
      obtain ⟨⟨hSU, hSc⟩, ha⟩ := hS
      refine ⟨⟨sdiff_subset, by rw [card_sdiff_of_subset hSU, hSc]; omega⟩, ?_⟩
      have h1 := key (U \ S) sdiff_subset
      rw [Finset.sdiff_sdiff_eq_self hSU] at h1
      have : (((U \ S) ∩ T).card : ℝ) = T.card - (S ∩ T).card := by
        rw [eq_sub_iff_add_eq, add_comm]; exact_mod_cast h1
      linarith
    · intro S hS
      simp only [mem_coe, mem_filter, mem_powersetCard] at hS
      exact Finset.sdiff_sdiff_eq_self hS.1.1
    · intro S hS
      simp only [mem_coe, mem_filter, mem_powersetCard] at hS
      exact Finset.sdiff_sdiff_eq_self hS.1.1
  rw [hcard]
  have hru' : U.card - r ≤ U.card := Nat.sub_le _ _
  have hmgf := sum_exp_le U T hT (U.card - r) hru' φ hφ
  have hmk : (((U.powersetCard (U.card - r)).filter fun S => (T.card : ℝ) - a ≤ ((S ∩ T).card : ℝ)).card : ℝ) *
      Real.exp (φ * (T.card - a)) ≤ ∑ S ∈ U.powersetCard (U.card - r), Real.exp (φ * (S ∩ T).card) := by
    rw [← nsmul_eq_mul, ← sum_const]
    calc ∑ _S ∈ (U.powersetCard (U.card - r)).filter fun S => (T.card : ℝ) - a ≤ ((S ∩ T).card : ℝ),
          Real.exp (φ * (T.card - a))
        ≤ ∑ S ∈ (U.powersetCard (U.card - r)).filter fun S => (T.card : ℝ) - a ≤ ((S ∩ T).card : ℝ),
            Real.exp (φ * (S ∩ T).card) :=
          sum_le_sum fun S hS => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (mem_filter.1 hS).2 hφ)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have hUr : (0 : ℝ) < U.card := by exact_mod_cast hU
  set p : ℝ := r / U.card with hp
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hUr]; exact_mod_cast hru
  have hp0 : 0 ≤ p := by positivity
  have hcast : (((U.card - r : ℕ) : ℝ)) / U.card = 1 - p := by
    rw [Nat.cast_sub hru, hp]; field_simp
  rw [hcast, Nat.choose_symm hru] at hmgf
  -- `1 + (1 − p)(e^φ − 1) = e^φ (1 + p (e^{−φ} − 1))`
  have he : 1 + (1 - p) * (Real.exp φ - 1) = Real.exp φ * (1 + p * (Real.exp (-φ) - 1)) := by
    rw [Real.exp_neg]; field_simp; ring
  rw [he, mul_pow] at hmgf
  have hy : -1 ≤ p * (Real.exp (-φ) - 1) := by
    have : 0 < Real.exp (-φ) := Real.exp_pos _
    nlinarith
  have hpow := one_add_pow_le_exp hy T.card
  have hC : (0 : ℝ) ≤ U.card.choose r := by positivity
  have h1 := hmk.trans hmgf
  rw [← Real.exp_natCast_mul] at h1
  have h2 : (((U.powersetCard (U.card - r)).filter fun S => (T.card : ℝ) - a ≤ ((S ∩ T).card : ℝ)).card : ℝ) ≤
      (U.card.choose r : ℝ) * (Real.exp (T.card * φ) * (1 + p * (Real.exp (-φ) - 1)) ^ T.card) /
        Real.exp (φ * (T.card - a)) := by
    rw [le_div_iff₀ (Real.exp_pos _)]; linarith
  refine h2.trans ?_
  rw [mul_comm (Real.exp _) _, ← mul_assoc, mul_div_assoc]
  calc (U.card.choose r : ℝ) * (1 + p * (Real.exp (-φ) - 1)) ^ T.card *
        (Real.exp (T.card * φ) / Real.exp (φ * (T.card - a)))
      ≤ (U.card.choose r : ℝ) * Real.exp (T.card * (p * (Real.exp (-φ) - 1))) *
        (Real.exp (T.card * φ) / Real.exp (φ * (T.card - a))) := by gcongr
    _ = _ := by
      rw [← Real.exp_sub, mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The Poisson rate `h(x) = x log x − x + 1`. -/
noncomputable def hRate (x : ℝ) : ℝ := x * Real.log x - x + 1

theorem upper_tail_rate (U T : Finset α) (hT : T ⊆ U) (r : ℕ) (hru : r ≤ U.card) (hU : 0 < U.card) (θ : ℝ)
    (hθ : 1 ≤ θ) :
    (((U.powersetCard r).filter fun S => θ * (r / U.card * T.card) ≤ ((S ∩ T).card : ℝ)).card : ℝ) ≤
      (U.card.choose r : ℝ) * Real.exp (-((r / U.card * T.card) * hRate θ)) := by
  have hθ0 : 0 < θ := by linarith
  refine (upper_tail U T hT r hru hU (Real.log θ) _ (Real.log_nonneg hθ)).trans (le_of_eq ?_)
  rw [Real.exp_log hθ0, hRate]; congr 2; ring

theorem lower_tail_rate (U T : Finset α) (hT : T ⊆ U) (r : ℕ) (hru : r ≤ U.card) (hU : 0 < U.card) (θ : ℝ)
    (hθ0 : 0 < θ) (hθ : θ ≤ 1) :
    (((U.powersetCard r).filter fun S => ((S ∩ T).card : ℝ) ≤ θ * (r / U.card * T.card)).card : ℝ) ≤
      (U.card.choose r : ℝ) * Real.exp (-((r / U.card * T.card) * hRate θ)) := by
  have hφ : 0 ≤ -Real.log θ := by linarith [Real.log_nonpos hθ0.le hθ]
  refine (lower_tail U T hT r hru hU (-Real.log θ) _ hφ).trans (le_of_eq ?_)
  rw [neg_neg, Real.exp_log hθ0, hRate]; congr 2; ring

theorem hRate_one_add {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : t ^ 2 / 3 ≤ hRate (1 + t) := by
  unfold hRate
  have h := Real.le_log_one_add_of_nonneg ht0
  have h2 : (1 + t) * (2 * t / (t + 2)) - t = t ^ 2 / (t + 2) := by field_simp; ring
  have h3 : t ^ 2 / 3 ≤ t ^ 2 / (t + 2) := div_le_div_of_nonneg_left (sq_nonneg t) (by linarith) (by linarith)
  have h4 : (1 + t) * (2 * t / (t + 2)) ≤ (1 + t) * Real.log (1 + t) := mul_le_mul_of_nonneg_left h (by linarith)
  nlinarith

theorem exp_neg_bound {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Real.exp (-t) - 1 + t * (1 - t) ≤ -(t ^ 2 / 3) := by
  have hq := Real.quadratic_le_exp_of_nonneg ht0
  have hD : 0 < 1 + t + t ^ 2 / 2 := by positivity
  have he : Real.exp (-t) ≤ 1 / (1 + t + t ^ 2 / 2) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hD hq
  have : 1 / (1 + t + t ^ 2 / 2) ≤ 1 - t * (1 - t) - t ^ 2 / 3 := by
    rw [div_le_iff₀ hD]
    nlinarith [sq_nonneg t, pow_nonneg ht0 3, pow_nonneg ht0 4]
  linarith

theorem upper_tail_dev (U T : Finset α) (hT : T ⊆ U) (r : ℕ) (hru : r ≤ U.card) (hU : 0 < U.card) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (((U.powersetCard r).filter fun S => (1 + t) * (r / U.card * T.card) ≤ ((S ∩ T).card : ℝ)).card : ℝ) ≤
      (U.card.choose r : ℝ) * Real.exp (-(t ^ 2 * (r / U.card * T.card) / 3)) := by
  refine (upper_tail_rate U T hT r hru hU (1 + t) (by linarith)).trans ?_
  have hμ : 0 ≤ (r : ℝ) / U.card * T.card := by positivity
  gcongr
  have := hRate_one_add ht0.le ht1
  nlinarith

theorem lower_tail_dev (U T : Finset α) (hT : T ⊆ U) (r : ℕ) (hru : r ≤ U.card) (hU : 0 < U.card) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (((U.powersetCard r).filter fun S => ((S ∩ T).card : ℝ) ≤ (1 - t) * (r / U.card * T.card)).card : ℝ) ≤
      (U.card.choose r : ℝ) * Real.exp (-(t ^ 2 * (r / U.card * T.card) / 3)) := by
  refine (lower_tail U T hT r hru hU t _ ht0.le).trans ?_
  have hμ : 0 ≤ (r : ℝ) / U.card * T.card := by positivity
  gcongr
  have := exp_neg_bound ht0.le ht1
  nlinarith

/-- **Complement count**: `S ↦ U \ S` matches `r`-subsets with `|T| − |S ∩ T|` to `(u − r)`-subsets with `|S ∩ T|`. -/
theorem card_filter_compl (U T : Finset α) (hT : T ⊆ U) (r : ℕ) (hru : r ≤ U.card) (P : ℝ → Prop)
    [DecidablePred P] :
    ((U.powersetCard r).filter fun S => P ((T.card : ℝ) - (S ∩ T).card)).card =
      ((U.powersetCard (U.card - r)).filter fun S => P ((S ∩ T).card)).card := by
  have key : ∀ S ⊆ U, ((U \ S) ∩ T).card + (S ∩ T).card = T.card := by
    intro S _
    have e : (U \ S) ∩ T = T \ S := by
      ext i; simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨⟨hT h', h⟩, h'⟩
    rw [e, inter_comm S T]
    exact card_sdiff_add_card_inter T S
  refine card_nbij' (fun S => U \ S) (fun S => U \ S) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS ⊢
    obtain ⟨⟨hSU, hSc⟩, ha⟩ := hS
    refine ⟨⟨sdiff_subset, by rw [card_sdiff_of_subset hSU, hSc]⟩, ?_⟩
    have := key S hSU
    have e : (((U \ S) ∩ T).card : ℝ) = T.card - (S ∩ T).card := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast this
    rw [e]; exact ha
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS ⊢
    obtain ⟨⟨hSU, hSc⟩, ha⟩ := hS
    refine ⟨⟨sdiff_subset, by rw [card_sdiff_of_subset hSU, hSc]; omega⟩, ?_⟩
    have h1 := key (U \ S) sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self hSU] at h1
    have e : (T.card : ℝ) - ((U \ S) ∩ T).card = (S ∩ T).card := by
      rw [sub_eq_iff_eq_add]; exact_mod_cast h1.symm
    rw [e]; exact ha
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS
    exact Finset.sdiff_sdiff_eq_self hS.1.1
  · intro S hS
    simp only [mem_coe, mem_filter, mem_powersetCard] at hS
    exact Finset.sdiff_sdiff_eq_self hS.1.1

/-- **Complementary lower tail** (Poisson rate): `P(|T ∖ S| ≤ θ μ̄) ≤ e^{−μ̄ h(θ)}` with `μ̄ = ((u − r)/u)|T|`. -/
theorem compl_lower_tail_rate (U T : Finset α) (hT : T ⊆ U) (r : ℕ) (hru : r ≤ U.card) (hU : 0 < U.card)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ : θ ≤ 1) :
    (((U.powersetCard r).filter fun S =>
        (T.card : ℝ) - (S ∩ T).card ≤ θ * (((U.card - r : ℕ) : ℝ) / U.card * T.card)).card : ℝ) ≤
      (U.card.choose r : ℝ) * Real.exp (-((((U.card - r : ℕ) : ℝ) / U.card * T.card) * hRate θ)) := by
  have h := card_filter_compl U T hT r hru (fun x => x ≤ θ * (((U.card - r : ℕ) : ℝ) / U.card * T.card))
  beta_reduce at h
  rw [h]
  have h2 := lower_tail_rate U T hT (U.card - r) (Nat.sub_le _ _) hU θ hθ0 hθ
  rwa [Nat.choose_symm hru] at h2

theorem hRate_nonneg {θ : ℝ} (hθ : 0 < θ) : 0 ≤ hRate θ := by
  unfold hRate
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hθ)
  rw [Real.log_inv] at h
  have h' : θ * (-Real.log θ) ≤ θ * (θ⁻¹ - 1) := mul_le_mul_of_nonneg_left h hθ.le
  rw [mul_sub, mul_inv_cancel₀ hθ.ne'] at h'
  linarith

end RegularSampling.Hypergeom
