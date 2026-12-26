/-
  Certified numerics on the machine: the sizes of the `F_p` program's values (math).

  Explicit bounds for the size hypotheses of `fpProg_HT`: the integer coefficients `cint` (`cint_abs_le`), the moment
  terms and the moments (`termM_abs_le`, `numMuM_abs_le`), the cumulants (`cumZ_abs_le`: `(2^r X)^r` from moments
  below `X`), the denominators and numerators of `piApx` (`pdN_le`, `pnZ_abs_le`).
-/
import RegularSampling.Machine.RM.FpProgM

namespace RegularSampling

namespace RM

namespace HL

open Num Finset IM IM.CumAux

/-! ### The moments -/

theorem cint_abs_le {Q a : ℕ} (ha : a ≤ 2 ^ Q) (n : ℕ) :
    |cint Q a n| ≤ (((n + 2) * (4 * n + 4) ^ n * 2 ^ (Q * (n + 1)) : ℕ) : ℤ) := by
  unfold cint
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ t ∈ range (n + 2), |bpc n t * (a : ℤ) ^ t * 2 ^ (Q * (n + 1 - t))| ≤
      (((4 * n + 4) ^ n * 2 ^ (Q * (n + 1)) : ℕ) : ℤ) := fun t ht => by
    have ht' := mem_range.1 ht
    rw [abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast, abs_two]
    have h1 : |bpc n t| ≤ ((4 * n + 4 : ℕ) : ℤ) ^ n :=
      (bpc_abs_le n t).trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega)) n)
    have h2 : ((a : ℤ)) ^ t * 2 ^ (Q * (n + 1 - t)) ≤ 2 ^ (Q * (n + 1)) := by
      calc ((a : ℤ)) ^ t * 2 ^ (Q * (n + 1 - t)) ≤ ((2 : ℤ) ^ Q) ^ t * 2 ^ (Q * (n + 1 - t)) := by
            gcongr; exact_mod_cast ha
        _ = 2 ^ (Q * (n + 1)) := by
            rw [← pow_mul, ← pow_add]; congr 1
            rw [← Nat.mul_add]; congr 1; omega
    push_cast
    calc |bpc n t| * (a : ℤ) ^ t * 2 ^ (Q * (n + 1 - t)) = |bpc n t| * ((a : ℤ) ^ t * 2 ^ (Q * (n + 1 - t))) := by
          ring
      _ ≤ (4 * n + 4 : ℤ) ^ n * 2 ^ (Q * (n + 1)) := by
          gcongr
          · exact_mod_cast h1
  calc ∑ t ∈ range (n + 2), |bpc n t * (a : ℤ) ^ t * 2 ^ (Q * (n + 1 - t))|
      ≤ ∑ _t ∈ range (n + 2), (((4 * n + 4) ^ n * 2 ^ (Q * (n + 1)) : ℕ) : ℤ) := sum_le_sum hterm
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- The bound on one factor `cint` of a moment term. -/
def cnB (ℓ₀ Q : ℕ) : ℕ := (ℓ₀ + 2) * (4 * ℓ₀ + 4) ^ ℓ₀ * 2 ^ (Q * (ℓ₀ + 1))

/-- The bound on a moment term. -/
def tmB (ℓ₀ Q s B : ℕ) : ℕ := cnB ℓ₀ Q ^ s * B ^ (s * ℓ₀) * (ℓ₀ ^ ℓ₀) ^ s * (s * ℓ₀ * (4 * B)) ^ (s * ℓ₀)

theorem cint_le_cnB {Q a : ℕ} (ha : a ≤ 2 ^ Q) {ℓ₀ n : ℕ} (hn : n ≤ ℓ₀) : |cint Q a n| ≤ (cnB ℓ₀ Q : ℤ) := by
  refine (cint_abs_le ha n).trans ?_
  unfold cnB
  have h1 : (4 * n + 4) ^ n ≤ (4 * ℓ₀ + 4) ^ ℓ₀ :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) hn)
  have h2 : 2 ^ (Q * (n + 1)) ≤ 2 ^ (Q * (ℓ₀ + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul (by omega) h1) h2

/-- **A moment term is bounded.** -/
theorem termM_abs_le {m ℓ₀ s Q : ℕ} {A : ℕ → ℕ → ℤ} {D : ℤ} {a : ℕ → ℕ → ℕ} {B : ℕ} (hm0 : 0 < m)
    (hℓ : 3 ≤ ℓ₀) (ha : ∀ j k, a j k ≤ 2 ^ Q) (hB1 : 1 ≤ B) (hA : ∀ j k, j < m → k < m → |A j k| ≤ B)
    (hD : |D| ≤ B) (τ : ℕ) : |termM m ℓ₀ s A D Q a τ| ≤ (tmB ℓ₀ Q s B : ℤ) := by
  have hB1' : (1 : ℤ) ≤ B := by exact_mod_cast hB1
  have hLs := tLs_le hm0 hℓ s τ
  unfold termM
  split_ifs with h1 h2
  · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hc : |∏ i ∈ range s, cint Q (a (tJf m ℓ₀ τ i) (tKf m ℓ₀ τ i)) (tLf m ℓ₀ τ i - 1)| ≤
        (cnB ℓ₀ Q : ℤ) ^ s := by
      rw [abs_prod]
      calc ∏ i ∈ range s, |cint Q (a (tJf m ℓ₀ τ i) (tKf m ℓ₀ τ i)) (tLf m ℓ₀ τ i - 1)|
          ≤ ∏ _i ∈ range s, (cnB ℓ₀ Q : ℤ) := prod_le_prod₀ (fun _ _ => abs_nonneg _)
            (fun i _ => cint_le_cnB (ha _ _) (by have := tLf_le hm0 hℓ τ i; omega))
        _ = _ := by rw [prod_const, card_range]
    have hdp : |D ^ ((s * ℓ₀ - tLs m ℓ₀ s τ) / 2)| ≤ (B : ℤ) ^ (s * ℓ₀) := by
      rw [abs_pow]
      calc |D| ^ ((s * ℓ₀ - tLs m ℓ₀ s τ) / 2) ≤ (B : ℤ) ^ ((s * ℓ₀ - tLs m ℓ₀ s τ) / 2) :=
            pow_le_pow_left₀ (abs_nonneg _) hD _
        _ ≤ (B : ℤ) ^ (s * ℓ₀) := pow_le_pow_right₀ hB1' (by omega)
    have hds : |∏ i ∈ range s, (ℓ₀.descFactorial (ℓ₀ - tLf m ℓ₀ τ i) : ℤ)| ≤ ((ℓ₀ ^ ℓ₀ : ℕ) : ℤ) ^ s := by
      rw [abs_prod]
      calc ∏ i ∈ range s, |(ℓ₀.descFactorial (ℓ₀ - tLf m ℓ₀ τ i) : ℤ)| ≤ ∏ _i ∈ range s, ((ℓ₀ ^ ℓ₀ : ℕ) : ℤ) :=
            prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => by
              rw [Nat.abs_cast]
              exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_right (by omega) (by omega)))
        _ = _ := by rw [prod_const, card_range]
    have hw : |wkM m ℓ₀ s A τ| ≤ (((s * ℓ₀ : ℕ) : ℤ) * (4 * B)) ^ (s * ℓ₀) := by
      rw [wkM_eq_wickC m ℓ₀ s A τ le_rfl, bset_two_pow_sub_one le_rfl]
      have h4 : (1 : ℤ) ≤ 4 * B := by linarith
      refine (wickC_abs_le _ h4 (fun x y => cvM_abs_le m ℓ₀ s A hA hm0 τ x y) _).trans ?_
      rw [card_range]
      calc ((tLs m ℓ₀ s τ : ℤ) * (4 * B)) ^ tLs m ℓ₀ s τ ≤ (((s * ℓ₀ : ℕ) : ℤ) * (4 * B)) ^ tLs m ℓ₀ s τ := by
            gcongr
        _ ≤ _ := by
            rcases Nat.eq_zero_or_pos s with hs | hs
            · subst hs; simp at hLs; simp [hLs]
            · refine pow_le_pow_right₀ ?_ hLs
              have : (1 : ℤ) ≤ ((s * ℓ₀ : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
              nlinarith
    unfold tmB
    push_cast
    have := mul_le_mul (mul_le_mul (mul_le_mul hc hdp (abs_nonneg _) (by positivity)) hds (abs_nonneg _)
      (by positivity)) hw (abs_nonneg _) (by positivity)
    push_cast at this
    exact this
  · rw [abs_zero]; positivity
  · rw [abs_zero]; positivity

theorem tmB_mono (ℓ₀ Q B : ℕ) (hB1 : 1 ≤ B) (hℓ : 1 ≤ ℓ₀) {s s' : ℕ} (h : s ≤ s') : tmB ℓ₀ Q s B ≤ tmB ℓ₀ Q s' B := by
  unfold tmB
  have hc : 1 ≤ cnB ℓ₀ Q := Nat.one_le_iff_ne_zero.2 (by unfold cnB; positivity)
  have h3 : (s * ℓ₀ * (4 * B)) ^ (s * ℓ₀) ≤ (s' * ℓ₀ * (4 * B)) ^ (s' * ℓ₀) := by
    rcases Nat.eq_zero_or_pos s with hs | hs
    · subst hs; simp only [zero_mul, pow_zero]
      exact Nat.one_le_iff_ne_zero.2 (by
        rcases Nat.eq_zero_or_pos s' with h' | h'
        · subst h'; simp
        · exact pow_ne_zero _ (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)))
    · exact (Nat.pow_le_pow_left (by gcongr) _).trans
        (Nat.pow_le_pow_right (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by gcongr))
  have h1 : 1 ≤ ℓ₀ ^ ℓ₀ := Nat.one_le_pow _ _ (by omega)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hc h)
    (Nat.pow_le_pow_right hB1 (Nat.mul_le_mul_right _ h))) (Nat.pow_le_pow_right h1 h)) h3

/-- **The moments are bounded.** -/
theorem numMuM_abs_le {m ℓ₀ s Q : ℕ} {A : ℕ → ℕ → ℤ} {D : ℤ} {a : ℕ → ℕ → ℕ} {B : ℕ} (hm0 : 0 < m)
    (hℓ : 3 ≤ ℓ₀) (ha : ∀ j k, a j k ≤ 2 ^ Q) (hB1 : 1 ≤ B) (hA : ∀ j k, j < m → k < m → |A j k| ≤ B)
    (hD : |D| ≤ B) : |numMuM m ℓ₀ s A D Q a| ≤ ((tT m ℓ₀ ^ s * tmB ℓ₀ Q s B : ℕ) : ℤ) := by
  unfold numMuM
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ τ ∈ range (tT m ℓ₀ ^ s), |termM m ℓ₀ s A D Q a τ| ≤ ∑ _τ ∈ range (tT m ℓ₀ ^ s), (tmB ℓ₀ Q s B : ℤ) :=
        sum_le_sum fun τ _ => termM_abs_le hm0 hℓ ha hB1 hA hD τ
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-! ### The cumulants -/

/-- **Cumulants from bounded moments**: `|κ_r| ≤ (2^r X)^r`. -/
theorem cumZ_abs_le (μ : ℕ → ℤ) {X : ℤ} (hX : 1 ≤ X) : ∀ r, (∀ s, 1 ≤ s → s ≤ r → |μ s| ≤ X) →
    |cumZ μ r| ≤ (2 ^ r * X) ^ r := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hμ
    rcases r with _ | r
    · simp [cumZ]
    · rw [cumZ]
      have hB1 : (1 : ℤ) ≤ (2 ^ r * X) ^ r := one_le_pow₀ (by
        have : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
        nlinarith)
      have hterm : ∀ s : Fin r, |(Nat.choose r s : ℤ) * cumZ μ (s + 1) * μ (r - s)| ≤
          (Nat.choose r s : ℤ) * ((2 ^ r * X) ^ r * X) := fun s => by
        have hs := s.isLt
        have hc := ih (s + 1) (by omega) (fun t ht1 ht2 => hμ t ht1 (by omega))
        have hc' : |cumZ μ (s + 1)| ≤ (2 ^ r * X) ^ r := by
          refine hc.trans ((pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ ?_ (by omega)))
          · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith)
          · have : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
            nlinarith
        have hm := hμ (r - s) (by omega) (by omega)
        rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
        gcongr
      have hsum : |∑ s : Fin r, (Nat.choose r s : ℤ) * cumZ μ (s + 1) * μ (r - s)| ≤
          2 ^ r * ((2 ^ r * X) ^ r * X) := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun s _ => hterm s).trans ?_)
        rw [← sum_mul]
        gcongr
        have : ∑ s : Fin r, (Nat.choose r s : ℤ) ≤ ∑ s ∈ range (r + 1), (Nat.choose r s : ℤ) := by
          rw [Fin.sum_univ_eq_sum_range (fun s => (Nat.choose r s : ℤ))]
          exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ r)) (fun _ _ _ => by positivity)
        refine this.trans (le_of_eq ?_)
        exact_mod_cast Nat.sum_range_choose r
      have hμ1 := hμ (r + 1) (by omega) le_rfl
      calc |μ (r + 1) - ∑ s : Fin r, (Nat.choose r s : ℤ) * cumZ μ (s + 1) * μ (r - s)|
          ≤ X + 2 ^ r * ((2 ^ r * X) ^ r * X) := (abs_sub _ _).trans (add_le_add hμ1 hsum)
        _ ≤ 2 ^ (r + 1) * (2 ^ r * X) ^ r * X := by
            have : X ≤ 2 ^ r * ((2 ^ r * X) ^ r * X) := by
              have h2 : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
              have h3 : 1 ≤ (2 ^ r * X) ^ r * X := by nlinarith
              nlinarith
            rw [pow_succ]; nlinarith
        _ ≤ (2 ^ (r + 1) * X) ^ (r + 1) := by
            rw [pow_succ (2 ^ (r + 1) * X)]
            have h2 : (2 ^ r * X) ^ r ≤ (2 ^ (r + 1) * X) ^ r :=
              pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) (by omega)) (by linarith)) _
            have h3 : (0 : ℤ) ≤ 2 ^ (r + 1) * X := by positivity
            nlinarith

/-! ### `π` -/

theorem two_mul_le_four_pow : ∀ N : ℕ, 2 * N ≤ 4 ^ N
  | 0 => by norm_num
  | N + 1 => by
    have := two_mul_le_four_pow N
    have : 1 ≤ 4 ^ N := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]; omega

theorem prod_odd_le (N : ℕ) : ∏ j ∈ range N, (2 * j + 1) ≤ 4 ^ (N * N) := by
  calc ∏ j ∈ range N, (2 * j + 1) ≤ ∏ _j ∈ range N, (2 * N) :=
        prod_le_prod fun j hj => by have := mem_range.1 hj; omega
    _ = (2 * N) ^ N := by rw [prod_const, card_range]
    _ ≤ (4 ^ N) ^ N := Nat.pow_le_pow_left (two_mul_le_four_pow N) N
    _ = 4 ^ (N * N) := by rw [← pow_mul]

theorem c1195_le (N : ℕ) : 5 ^ (2 * N - 1) * 239 ^ (2 * N - 1) ≤ 4 ^ (11 * N) := by
  calc 5 ^ (2 * N - 1) * 239 ^ (2 * N - 1) = 1195 ^ (2 * N - 1) := by rw [← mul_pow]; norm_num
    _ ≤ 1195 ^ (2 * N) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (1195 ^ 2) ^ N := by rw [← pow_mul]
    _ ≤ (4 ^ 11) ^ N := Nat.pow_le_pow_left (by norm_num) N
    _ = 4 ^ (11 * N) := by rw [← pow_mul]

/-- **The denominator of `piApx`.** -/
theorem pdN_le (N : ℕ) : pdN N ≤ 4 ^ (N * N + 11 * N) := by
  unfold pdN
  rw [mul_assoc, pow_add]
  exact Nat.mul_le_mul (prod_odd_le N) (c1195_le N)

/-- **The numerator of `piApx`.** -/
theorem pnZ_abs_le (N : ℕ) : |pnZ N| ≤ ((4 ^ (N * N + 12 * N + 3) : ℕ) : ℤ) := by
  unfold pnZ
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ n ∈ range N, |(-1 : ℤ) ^ n * (∏ j ∈ range N, if j = n then (1 : ℤ) else 2 * j + 1) *
      (16 * 5 ^ (2 * (N - 1 - n)) * 239 ^ (2 * N - 1) - 4 * 239 ^ (2 * (N - 1 - n)) * 5 ^ (2 * N - 1))| ≤
      ((4 ^ (N * N) * (20 * 4 ^ (11 * N)) : ℕ) : ℤ) := fun n hn => by
    have hn' := mem_range.1 hn
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have hp : |∏ j ∈ range N, if j = n then (1 : ℤ) else 2 * j + 1| ≤ ((4 ^ (N * N) : ℕ) : ℤ) := by
      rw [abs_prod]
      calc ∏ j ∈ range N, |if j = n then (1 : ℤ) else 2 * j + 1| ≤ ∏ j ∈ range N, ((2 * j + 1 : ℕ) : ℤ) :=
            prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => by
              split_ifs
              · rw [abs_one]; exact_mod_cast (by omega : 1 ≤ 2 * j + 1)
              · rw [abs_of_nonneg (by positivity)]; push_cast; rfl)
        _ = ((∏ j ∈ range N, (2 * j + 1) : ℕ) : ℤ) := by push_cast; rfl
        _ ≤ _ := by exact_mod_cast prod_odd_le N
    have h5 : 5 ^ (2 * (N - 1 - n)) ≤ 5 ^ (2 * N - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h239 : 239 ^ (2 * (N - 1 - n)) ≤ 239 ^ (2 * N - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hc := c1195_le N
    have hd : |(16 * 5 ^ (2 * (N - 1 - n)) * 239 ^ (2 * N - 1) - 4 * 239 ^ (2 * (N - 1 - n)) * 5 ^ (2 * N - 1) : ℤ)|
        ≤ ((20 * 4 ^ (11 * N) : ℕ) : ℤ) := by
      have e1 : (16 * 5 ^ (2 * (N - 1 - n)) * 239 ^ (2 * N - 1) : ℤ) ≤ ((16 * 4 ^ (11 * N) : ℕ) : ℤ) := by
        have : 16 * 5 ^ (2 * (N - 1 - n)) * 239 ^ (2 * N - 1) ≤ 16 * 4 ^ (11 * N) := by
          calc 16 * 5 ^ (2 * (N - 1 - n)) * 239 ^ (2 * N - 1) ≤ 16 * 5 ^ (2 * N - 1) * 239 ^ (2 * N - 1) := by gcongr
            _ ≤ 16 * 4 ^ (11 * N) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hc
        exact_mod_cast this
      have e2 : (4 * 239 ^ (2 * (N - 1 - n)) * 5 ^ (2 * N - 1) : ℤ) ≤ ((4 * 4 ^ (11 * N) : ℕ) : ℤ) := by
        have : 4 * 239 ^ (2 * (N - 1 - n)) * 5 ^ (2 * N - 1) ≤ 4 * 4 ^ (11 * N) := by
          calc 4 * 239 ^ (2 * (N - 1 - n)) * 5 ^ (2 * N - 1) ≤ 4 * 239 ^ (2 * N - 1) * 5 ^ (2 * N - 1) := by gcongr
            _ ≤ 4 * 4 ^ (11 * N) := by rw [mul_assoc, mul_comm (239 ^ _)]; exact Nat.mul_le_mul_left _ hc
        exact_mod_cast this
      have p1 : (0 : ℤ) ≤ 16 * 5 ^ (2 * (N - 1 - n)) * 239 ^ (2 * N - 1) := by positivity
      have p2 : (0 : ℤ) ≤ 4 * 239 ^ (2 * (N - 1 - n)) * 5 ^ (2 * N - 1) := by positivity
      rw [abs_le]; push_cast at e1 e2 ⊢; constructor <;> linarith
    calc |∏ j ∈ range N, if j = n then (1 : ℤ) else 2 * j + 1| *
          |(16 * 5 ^ (2 * (N - 1 - n)) * 239 ^ (2 * N - 1) - 4 * 239 ^ (2 * (N - 1 - n)) * 5 ^ (2 * N - 1) : ℤ)|
        ≤ ((4 ^ (N * N) : ℕ) : ℤ) * ((20 * 4 ^ (11 * N) : ℕ) : ℤ) :=
          mul_le_mul hp hd (abs_nonneg _) (by positivity)
      _ = _ := by push_cast; ring
  calc ∑ n ∈ range N, _ ≤ ∑ _n ∈ range N, ((4 ^ (N * N) * (20 * 4 ^ (11 * N)) : ℕ) : ℤ) := sum_le_sum hterm
    _ = ((N * (4 ^ (N * N) * (20 * 4 ^ (11 * N))) : ℕ) : ℤ) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; rfl
    _ ≤ _ := by
        have h1 : N ≤ 4 ^ N := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by norm_num) N)
        have : N * (4 ^ (N * N) * (20 * 4 ^ (11 * N))) ≤ 4 ^ (N * N + 12 * N + 3) := by
          calc N * (4 ^ (N * N) * (20 * 4 ^ (11 * N))) ≤ 4 ^ N * (4 ^ (N * N) * (4 ^ 3 * 4 ^ (11 * N))) := by
                gcongr; norm_num
            _ = 4 ^ (N * N + 12 * N + 3) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
        exact_mod_cast this

end HL

end RM

end RegularSampling
