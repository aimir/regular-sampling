/-
  Certified numerics: the β-model solution `β*` by an integer algorithm.

  Fixed point with `Q` bits; the box is `[L, L + 2^W/2^Q]` with `L = −L_q/2^Q`, and a vector `β` is stored as
  naturals `u_j = 2^Q (β_j − L) ∈ [0, 2^W]`. One round, for every `j` from the same `u`:
  * the coordinate sum `gT u j v ≈ 2^Q Σ_{k ≠ j} λ(b + β_k)` at `b = L + v/2^Q`, from the fixed-point exponential and
    logistic (`FixExp`);
  * an integer bisection `ibis` over `v ∈ [0, 2^W]` comparing `gT` with `2^Q y_j`;
  * the update `u_j ← ⌊(u_j + v)/2⌋`.
  Starting from `β = 0`, `betaAlg_conv` bounds the error after `t + 1` rounds through `box_conv` (`BetaIter`).
-/
import RegularSampling.Analysis.BetaIter
import RegularSampling.Analysis.FixExp

namespace RegularSampling.Num

open Finset IM IM.BetaIter IM.MVAux

/-! ### Integer bisection -/

/-- Integer bisection on `[lo, lo + 2^q]`: keep the left half when `cmp` holds at the midpoint. -/
def ibis (cmp : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | q + 1, lo => if cmp (lo + 2 ^ q) then ibis cmp q lo else ibis cmp q (lo + 2 ^ q)

theorem ibis_spec (cmp : ℕ → Bool) (G : ℕ → ℝ) (y ε : ℝ) (V : ℕ)
    (hcmp : ∀ v, v ≤ V → (cmp v = true → y - ε ≤ G v) ∧ (cmp v = false → G v ≤ y + ε)) :
    ∀ q lo, lo + 2 ^ q ≤ V → G lo ≤ y + ε → y - ε ≤ G (lo + 2 ^ q) →
      G (ibis cmp q lo) ≤ y + ε ∧ y - ε ≤ G (ibis cmp q lo + 1) ∧ lo ≤ ibis cmp q lo ∧
        ibis cmp q lo + 1 ≤ lo + 2 ^ q
  | 0, lo, _, hl, hu => by simp only [ibis, pow_zero] at hu ⊢; exact ⟨hl, hu, le_rfl, le_rfl⟩
  | q + 1, lo, hV, hl, hu => by
    have hq : lo + 2 ^ q ≤ V := by rw [pow_succ] at hV; omega
    simp only [ibis]
    split_ifs with hc
    · have h := ibis_spec cmp G y ε V hcmp q lo hq hl ((hcmp _ hq).1 hc)
      exact ⟨h.1, h.2.1, h.2.2.1, by rw [pow_succ]; omega⟩
    · have hc' : cmp (lo + 2 ^ q) = false := by simpa using hc
      have h := ibis_spec cmp G y ε V hcmp q (lo + 2 ^ q) (by rw [pow_succ] at hV; omega) ((hcmp _ hq).2 hc') (by
        rw [show lo + 2 ^ q + 2 ^ q = lo + 2 ^ (q + 1) by rw [pow_succ]; ring]; exact hu)
      exact ⟨h.1, h.2.1, by omega, by rw [pow_succ]; omega⟩

theorem ibis_le (cmp : ℕ → Bool) : ∀ q lo, ibis cmp q lo + 1 ≤ lo + 2 ^ q
  | 0, lo => by simp [ibis]
  | q + 1, lo => by
    simp only [ibis]
    split_ifs
    · have := ibis_le cmp q lo; rw [pow_succ]; omega
    · have := ibis_le cmp q (lo + 2 ^ q); rw [pow_succ]; omega

/-! ### The algorithm -/

/-- Parameters: fixed-point bits, Taylor terms, box width exponent, box offset `L_q = −2^Q L`. -/
structure BP where
  Q : ℕ
  N : ℕ
  W : ℕ
  Lq : ℕ

variable {m : ℕ}

/-- `≈ 2^Q e^{−2L}`. -/
def eC (P : BP) : ℕ := expFix P.Q (2 * P.Lq) P.N

/-- `≈ 2^Q Σ_{k ≠ j} λ(b + β_k)`. -/
def gT (P : BP) (u : Fin m → ℕ) (j : Fin m) (v : ℕ) : ℕ :=
  ∑ k ∈ univ.erase j, lamFix P.Q (eC P) (expFix P.Q (v + u k) P.N)

def cmpT (P : BP) (y : Fin m → ℕ) (u : Fin m → ℕ) (j : Fin m) (v : ℕ) : Bool := decide (2 ^ P.Q * y j ≤ gT P u j v)

/-- The coordinate solution by bisection. -/
def solT (P : BP) (y : Fin m → ℕ) (u : Fin m → ℕ) (j : Fin m) : ℕ := ibis (cmpT P y u j) P.W 0

def stepT (P : BP) (y : Fin m → ℕ) (u : Fin m → ℕ) : Fin m → ℕ := fun j => (u j + solT P y u j) / 2

/-- The iterates, from `β = 0`. -/
def iterT (P : BP) (y : Fin m → ℕ) : ℕ → Fin m → ℕ
  | 0 => fun _ => P.Lq
  | t + 1 => stepT P y (iterT P y t)

/-- The real vector of the stored naturals. -/
noncomputable def betaOf (P : BP) (u : Fin m → ℕ) (j : Fin m) : ℝ := ((u j : ℝ) - P.Lq) / 2 ^ P.Q

theorem iterT_le (P : BP) (y : Fin m → ℕ) (hL : P.Lq ≤ 2 ^ P.W) : ∀ t j, iterT P y t j ≤ 2 ^ P.W
  | 0, j => hL
  | t + 1, j => by
    have h1 := iterT_le P y hL t j
    have h2 := ibis_le (cmpT P y (iterT P y t) j) P.W 0
    show (iterT P y t j + solT P y (iterT P y t) j) / 2 ≤ 2 ^ P.W
    unfold solT; omega

/-! ### The error of the coordinate sums -/

theorem exp_logistic (s c : ℝ) : Real.exp s / (Real.exp c + Real.exp s) = logistic (s - c) := by
  rw [logistic_eq, Real.exp_sub]
  field_simp

/-- The exponential error bound at arguments up to `X`. -/
noncomputable def dEr (P : BP) (X : ℝ) : ℝ := P.N * Real.exp X + 2 ^ P.Q * (X ^ P.N / P.N.factorial * 2)

theorem expFix_le_X (P : BP) (z : ℕ) (X : ℝ) (hzX : fx P.Q z ≤ X) (hN : 2 * X ≤ P.N + 1) :
    |(expFix P.Q z P.N : ℝ) - 2 ^ P.Q * Real.exp (fx P.Q z)| ≤ dEr P X := by
  have hx := fx_nonneg P.Q z
  refine (expFix_err P.Q z P.N (by rw [div_le_iff₀ (by positivity)]; linarith)).trans ?_
  unfold dEr
  gcongr

/-- **The comparator's coordinate sums** are within `(m − 1)(δ + 1)` units. -/
theorem gT_err (P : BP) (u : Fin m → ℕ) (j : Fin m) (v : ℕ) (X : ℝ) (hm : 1 ≤ m)
    (hX : ∀ z : ℕ, z ≤ 2 ^ (P.W + 1) → fx P.Q z ≤ X) (hN : 2 * X ≤ P.N + 1)
    (hδ : dEr P X ≤ 2 ^ P.Q / 2) (hL : P.Lq ≤ 2 ^ P.W) (hu : ∀ k, u k ≤ 2 ^ P.W) (hv : v ≤ 2 ^ P.W) :
    |(gT P u j v : ℝ) - 2 ^ P.Q * gco (betaOf P u) j (-(P.Lq : ℝ) / 2 ^ P.Q + v / 2 ^ P.Q)| ≤
      ((m : ℝ) - 1) * (dEr P X + 1) := by
  unfold gT gco
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← card_erase_real j, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun k _ => ?_
  have hEc := expFix_le_X P (2 * P.Lq) X (hX _ (by rw [pow_succ]; omega)) hN
  have hEs := expFix_le_X P (v + u k) X (hX _ (by rw [pow_succ]; have := hu k; omega)) hN
  have h := lamFix_err P.Q (eC P) (expFix P.Q (v + u k) P.N) (fx P.Q (v + u k)) (fx P.Q (2 * P.Lq)) (dEr P X)
    (fx_nonneg _ _) (fx_nonneg _ _) hδ hEs hEc
  rw [exp_logistic] at h
  refine le_of_eq_of_le ?_ h
  congr 3
  unfold fx betaOf
  push_cast
  ring

/-! ### Convergence -/

noncomputable def wB (Lw Uw : ℝ) : ℝ := Real.exp (-(2 * max |Lw| |Uw|)) / 4
noncomputable def ρB (m : ℕ) (Lw Uw r : ℝ) : ℝ := r / (((m : ℝ) - 1) * wB Lw Uw)
noncomputable def aB (m : ℕ) (Lw Uw : ℝ) : ℝ := ((m : ℝ) - 2) * (wB Lw Uw / (((m : ℝ) - 1) * (1 / 4))) / 2

/-- The residual of the coordinate solutions. -/
noncomputable def rAlg (P : BP) (m : ℕ) (X : ℝ) : ℝ :=
  ((m : ℝ) - 1) * (dEr P X + 1) / 2 ^ P.Q + ((m : ℝ) - 1) / 2 / 2 ^ P.Q

/-- **The algorithm converges to `β*`.** With `R = (log(m − 1) + C)/2`, the box `[−L_q, 2^W − L_q]/2^Q` holding
`β*` `D` inside it, and the window `[L − 2^{−Q}, U]`, the error after `t + 1` rounds is `(1 − a)^t R + ρ/(2a) + ρ/2`. -/
theorem betaAlg_conv (P : BP) {y : Fin m → ℕ} {C : ℝ} (hm : 3 ≤ m) (ht : Tame C y) (X D : ℝ)
    (hL : P.Lq ≤ 2 ^ P.W)
    (hX : ∀ z : ℕ, z ≤ 2 ^ (P.W + 1) → fx P.Q z ≤ X) (hN : 2 * X ≤ P.N + 1) (hδ : dEr P X ≤ 2 ^ P.Q / 2)
    (hbox1 : (Real.log ((m : ℝ) - 1) + C) / 2 + D ≤ (P.Lq : ℝ) / 2 ^ P.Q)
    (hbox2 : (Real.log ((m : ℝ) - 1) + C) / 2 + D ≤ ((2 ^ P.W : ℕ) - (P.Lq : ℝ)) / 2 ^ P.Q)
    (hDR : (Real.log ((m : ℝ) - 1) + C) / 2 +
        ρB m (-(P.Lq : ℝ) / 2 ^ P.Q - 1 / 2 ^ P.Q) (((2 ^ P.W : ℕ) - (P.Lq : ℝ)) / 2 ^ P.Q) (rAlg P m X) /
          aB m (-(P.Lq : ℝ) / 2 ^ P.Q - 1 / 2 ^ P.Q) (((2 ^ P.W : ℕ) - (P.Lq : ℝ)) / 2 ^ P.Q) / 2 +
        ρB m (-(P.Lq : ℝ) / 2 ^ P.Q - 1 / 2 ^ P.Q) (((2 ^ P.W : ℕ) - (P.Lq : ℝ)) / 2 ^ P.Q) (rAlg P m X) / 2 ≤ D) :
    ∀ t j, |betaOf P (iterT P y (t + 1)) j - betaStar y j| ≤
      (1 - aB m (-(P.Lq : ℝ) / 2 ^ P.Q - 1 / 2 ^ P.Q) (((2 ^ P.W : ℕ) - (P.Lq : ℝ)) / 2 ^ P.Q)) ^ t *
          ((Real.log ((m : ℝ) - 1) + C) / 2) +
        ρB m (-(P.Lq : ℝ) / 2 ^ P.Q - 1 / 2 ^ P.Q) (((2 ^ P.W : ℕ) - (P.Lq : ℝ)) / 2 ^ P.Q) (rAlg P m X) /
          aB m (-(P.Lq : ℝ) / 2 ^ P.Q - 1 / 2 ^ P.Q) (((2 ^ P.W : ℕ) - (P.Lq : ℝ)) / 2 ^ P.Q) / 2 +
        ρB m (-(P.Lq : ℝ) / 2 ^ P.Q - 1 / 2 ^ P.Q) (((2 ^ P.W : ℕ) - (P.Lq : ℝ)) / 2 ^ P.Q) (rAlg P m X) / 2 := by
  classical
  have hm1 : 1 ≤ m := by omega
  set βs := betaStar y with hβs
  set R := (Real.log ((m : ℝ) - 1) + C) / 2 with hR
  set L : ℝ := -(P.Lq : ℝ) / 2 ^ P.Q with hLdef
  set U : ℝ := ((2 ^ P.W : ℕ) - (P.Lq : ℝ)) / 2 ^ P.Q with hUdef
  set r := rAlg P m X with hr
  have hQ : (0 : ℝ) < 2 ^ P.Q := by positivity
  have hBs : ∀ j, |βs j| ≤ R := fun j => betaStar_abs_le hm ht j
  have hF : ∀ j, gco βs j (βs j) = y j := by
    intro j
    have := ht.1 j
    rw [delta_complete'] at this
    show degMap βs j = y j
    linarith
  have hdE : 0 ≤ dEr P X := by
    have h := (abs_nonneg _).trans (expFix_le_X P 0 X (hX 0 (Nat.zero_le _)) hN)
    exact h
  have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hr0 : 0 ≤ r := by
    rw [hr]; unfold rAlg
    have : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    positivity
  set βt : ℕ → Fin m → ℝ := fun t => betaOf P (iterT P y t) with hβt
  set bt : ℕ → Fin m → ℝ := fun t j => 2 * βt (t + 1) j - βt t j with hbt
  have hu := iterT_le P y hL
  have hW2 : ((2 ^ P.W : ℕ) : ℝ) = (2 : ℝ) ^ P.W := by push_cast; rfl
  have hβ : ∀ t j, βt t j ∈ Set.Icc (L - 1 / 2 ^ P.Q) U := by
    intro t j
    have h1 := hu t j
    have h1' : (iterT P y t j : ℝ) ≤ ((2 ^ P.W : ℕ) : ℝ) := by exact_mod_cast h1
    simp only [hβt, betaOf, hLdef, hUdef]
    constructor
    · rw [show -(P.Lq : ℝ) / 2 ^ P.Q - 1 / 2 ^ P.Q = (-(P.Lq : ℝ) - 1) / 2 ^ P.Q by ring]
      exact div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg (iterT P y t j) : (0 : ℝ) ≤ _)]) hQ.le
    · exact div_le_div_of_nonneg_right (by linarith) hQ.le
  have hsol : ∀ t j, solT P y (iterT P y t) j + 1 ≤ 2 ^ P.W := fun t j => by
    have := ibis_le (cmpT P y (iterT P y t) j) P.W 0; unfold solT; omega
  -- `b = L + w/2^Q` with `w = 2⌊(u + v)/2⌋ − u ∈ [v − 1, v]`
  have hbw : ∀ t j, bt t j = L + ((2 * ((iterT P y t j + solT P y (iterT P y t) j) / 2) : ℕ) - (iterT P y t j : ℝ)) / 2 ^ P.Q := by
    intro t j
    simp only [hbt, hβt, betaOf, hLdef, iterT, stepT]
    push_cast
    field_simp
    ring
  have hwv : ∀ t j, (solT P y (iterT P y t) j : ℝ) - 1 ≤
      ((2 * ((iterT P y t j + solT P y (iterT P y t) j) / 2) : ℕ) : ℝ) - (iterT P y t j : ℝ) ∧
      ((2 * ((iterT P y t j + solT P y (iterT P y t) j) / 2) : ℕ) : ℝ) - (iterT P y t j : ℝ) ≤
        (solT P y (iterT P y t) j : ℝ) := by
    intro t j
    have h1 : 2 * ((iterT P y t j + solT P y (iterT P y t) j) / 2) + 1 ≥ iterT P y t j + solT P y (iterT P y t) j := by
      omega
    have h2 : 2 * ((iterT P y t j + solT P y (iterT P y t) j) / 2) ≤ iterT P y t j + solT P y (iterT P y t) j := by
      omega
    have h1' : ((2 * ((iterT P y t j + solT P y (iterT P y t) j) / 2) : ℕ) : ℝ) + 1 ≥
        (iterT P y t j : ℝ) + solT P y (iterT P y t) j := by exact_mod_cast h1
    have h2' : ((2 * ((iterT P y t j + solT P y (iterT P y t) j) / 2) : ℕ) : ℝ) ≤
        (iterT P y t j : ℝ) + solT P y (iterT P y t) j := by exact_mod_cast h2
    constructor <;> linarith
  have hb : ∀ t j, bt t j ∈ Set.Icc (L - 1 / 2 ^ P.Q) U := by
    intro t j
    rw [hbw]
    obtain ⟨h1, h2⟩ := hwv t j
    have h3 : (solT P y (iterT P y t) j : ℝ) + 1 ≤ ((2 ^ P.W : ℕ) : ℝ) := by exact_mod_cast hsol t j
    have h4 : (0 : ℝ) ≤ solT P y (iterT P y t) j := Nat.cast_nonneg _
    set w : ℝ := ((2 * ((iterT P y t j + solT P y (iterT P y t) j) / 2) : ℕ) : ℝ) - (iterT P y t j : ℝ)
    rw [hLdef, hUdef]
    have e1 : -(P.Lq : ℝ) / 2 ^ P.Q - 1 / 2 ^ P.Q = (-(P.Lq : ℝ) - 1) / 2 ^ P.Q := by ring
    have e2 : -(P.Lq : ℝ) / 2 ^ P.Q + w / 2 ^ P.Q = (-(P.Lq : ℝ) + w) / 2 ^ P.Q := by ring
    rw [e1, e2]
    exact ⟨div_le_div_of_nonneg_right (by linarith) hQ.le, div_le_div_of_nonneg_right (by linarith) hQ.le⟩
  have h0 : ∀ j, |βt 0 j - βs j| ≤ R := fun j => by
    simp only [hβt, betaOf, iterT, sub_self, zero_div, zero_sub, abs_neg]; exact hBs j
  have hstep : ∀ t j, βt (t + 1) j = (βt t j + bt t j) / 2 := fun t j => by simp only [hbt]; ring
  have hin : ∀ j, L + D ≤ βs j ∧ βs j ≤ U - D := fun j => by
    have := abs_le.1 (hBs j)
    constructor
    · rw [hLdef, neg_div]; linarith
    · rw [hUdef]; linarith
  -- the bisection
  have hbis : ∀ t j, gco (βt t) j L ≤ gco βs j (βs j) → gco βs j (βs j) ≤ gco (βt t) j U →
      |gco (βt t) j (bt t j) - gco βs j (βs j)| ≤ r := by
    intro t j hlo hhi
    rw [hF j] at hlo hhi ⊢
    set u := iterT P y t
    set ε : ℝ := ((m : ℝ) - 1) * (dEr P X + 1) / 2 ^ P.Q with hε
    have hε0 : 0 ≤ ε := by
      have : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
      positivity
    set G : ℕ → ℝ := fun w => gco (βt t) j (L + w / 2 ^ P.Q) with hG
    have hcmp : ∀ w, w ≤ 2 ^ P.W → (cmpT P y u j w = true → (y j : ℝ) - ε ≤ G w) ∧
        (cmpT P y u j w = false → G w ≤ (y j : ℝ) + ε) := by
      intro w hw
      have he := gT_err P u j w X hm1 hX hN hδ hL (hu t) hw
      rw [abs_le] at he
      have hGw : G w = gco (betaOf P u) j (-(P.Lq : ℝ) / 2 ^ P.Q + w / 2 ^ P.Q) := rfl
      rw [← hGw] at he
      constructor
      · intro hc
        have hc' : 2 ^ P.Q * y j ≤ gT P u j w := by simpa [cmpT] using hc
        have hc'' : (2 : ℝ) ^ P.Q * y j ≤ gT P u j w := by exact_mod_cast hc'
        calc (y j : ℝ) - ε = ((2 : ℝ) ^ P.Q * y j - ((m : ℝ) - 1) * (dEr P X + 1)) / 2 ^ P.Q := by
              rw [hε]; field_simp
          _ ≤ ((2 : ℝ) ^ P.Q * G w) / 2 ^ P.Q := div_le_div_of_nonneg_right (by linarith) hQ.le
          _ = G w := by field_simp
      · intro hc
        have hc' : ¬ 2 ^ P.Q * y j ≤ gT P u j w := by simpa [cmpT] using hc
        have hc'' : (gT P u j w : ℝ) < (2 : ℝ) ^ P.Q * y j := by
          have := Nat.lt_of_not_le hc'
          exact_mod_cast this
        calc G w = ((2 : ℝ) ^ P.Q * G w) / 2 ^ P.Q := by field_simp
          _ ≤ ((2 : ℝ) ^ P.Q * y j + ((m : ℝ) - 1) * (dEr P X + 1)) / 2 ^ P.Q :=
              div_le_div_of_nonneg_right (by linarith) hQ.le
          _ = (y j : ℝ) + ε := by rw [hε]; field_simp
    have hG0 : G 0 ≤ (y j : ℝ) + ε := by
      simp only [hG, Nat.cast_zero, zero_div, add_zero]; linarith
    have hGW : (y j : ℝ) - ε ≤ G (0 + 2 ^ P.W) := by
      simp only [hG, zero_add]
      have : L + ((2 ^ P.W : ℕ) : ℝ) / 2 ^ P.Q = U := by rw [hLdef, hUdef]; ring
      push_cast at this ⊢
      rw [this]; linarith
    obtain ⟨g1, g2, -, -⟩ := ibis_spec (cmpT P y u j) G (y j) ε (2 ^ P.W) hcmp P.W 0 (by omega) hG0 hGW
    have hv : ibis (cmpT P y u j) P.W 0 = solT P y u j := rfl
    rw [hv] at g1 g2
    simp only [hG] at g1 g2
    push_cast at g2
    -- Lipschitz steps
    obtain ⟨w1, w2⟩ := hwv t j
    have hbt' := hbw t j
    have hm' : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    have l1 := gco_lip (βt t) j (show L + (solT P y u j : ℝ) / 2 ^ P.Q ≤ L + ((solT P y u j : ℝ) + 1) / 2 ^ P.Q from by
      gcongr; linarith)
    have hb_le : bt t j ≤ L + (solT P y u j : ℝ) / 2 ^ P.Q := by
      rw [hbt']; gcongr
    have hb_ge : L + ((solT P y u j : ℝ) - 1) / 2 ^ P.Q ≤ bt t j := by
      rw [hbt']; gcongr
    have l2 := gco_lip (βt t) j hb_le
    have l3 := gco_lip (βt t) j hb_ge
    have l4 := gco_mono (βt t) j hb_le
    have l5 := gco_mono (βt t) j hb_ge
    have e1 : (L + ((solT P y u j : ℝ) + 1) / 2 ^ P.Q) - (L + (solT P y u j : ℝ) / 2 ^ P.Q) = 1 / 2 ^ P.Q := by ring
    have e2 : (L + (solT P y u j : ℝ) / 2 ^ P.Q) - (L + ((solT P y u j : ℝ) - 1) / 2 ^ P.Q) = 1 / 2 ^ P.Q := by ring
    rw [e1] at l1
    have l3' := gco_lip (βt t) j (show L + ((solT P y u j : ℝ) - 1) / 2 ^ P.Q ≤ L + (solT P y u j : ℝ) / 2 ^ P.Q from
      by gcongr; linarith)
    rw [e2] at l3'
    have hrr : r = ε + ((m : ℝ) - 1) / 4 / 2 ^ P.Q + ((m : ℝ) - 1) / 4 / 2 ^ P.Q := by
      rw [hr, hε]; unfold rAlg; ring
    have hq0 : 0 ≤ ((m : ℝ) - 1) / 4 / 2 ^ P.Q := by positivity
    have hq1 : ((m : ℝ) - 1) * (1 / 2 ^ P.Q / 4) = ((m : ℝ) - 1) / 4 / 2 ^ P.Q := by ring
    rw [hq1] at l1 l3'
    rw [hrr, abs_le]
    constructor
    · have c1 := l5.trans' (show gco (βt t) j (L + (solT P y u j : ℝ) / 2 ^ P.Q) - ((m : ℝ) - 1) / 4 / 2 ^ P.Q ≤
          gco (βt t) j (L + ((solT P y u j : ℝ) - 1) / 2 ^ P.Q) by linarith)
      linarith
    · linarith
  have := box_conv βs βt bt L U (L - 1 / 2 ^ P.Q) U D R r hm hr0 hin (by
    have : (0 : ℝ) < 1 / 2 ^ P.Q := by positivity
    linarith) le_rfl hβ hb h0 hstep hbis hDR
  intro t j
  exact this t j

end RegularSampling.Num
