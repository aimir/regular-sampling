/-
  Certified numerics: the exponent of `F_p` in exact integer arithmetic.

  * `bpc`: the coefficients of the integer polynomials `bp n` (`P₀ = X`, `P_{n+1} = X(1 − X)P_n′`) by the recursion
    `c_{n+1}(t + 1) = (t + 1) c_n(t + 1) − t c_n(t)` (`bp_coeff`), so at a dyadic `λ = a/2^Q` the Taylor coefficient
    is `c_{n+1}(λ) = i^{n+1} cint / (2^{Q(n+1)} (n+1)!)` with an integer `cint` (`taylorCoeff_dyadic`).
-/
import RegularSampling.Analysis.WickBits
import RegularSampling.Analysis.FpStageC
import RegularSampling.Analysis.TaylorPoly
import RegularSampling.Analysis.Border

namespace RegularSampling.IM

namespace CumAux

open Finset Polynomial ElemAux

/-! ### The coefficients of `bp n` -/

/-- The coefficients of `bp n`. -/
def bpc : ℕ → ℕ → ℤ
  | 0, t => if t = 1 then 1 else 0
  | _ + 1, 0 => 0
  | n + 1, t + 1 => (t + 1 : ℤ) * bpc n (t + 1) - t * bpc n t

theorem bp_coeff : ∀ n t, (bp n).coeff t = bpc n t
  | 0, t => by simp [bp, bpc, coeff_X, eq_comm]
  | n + 1, 0 => by simp [bp, bpc, mul_assoc]
  | n + 1, t + 1 => by
    have h : bp (n + 1) = X * derivative (bp n) - X ^ 2 * derivative (bp n) := by
      simp only [bp]; ring
    rw [h, coeff_sub, coeff_X_mul, coeff_derivative, bp_coeff n (t + 1), bpc]
    rcases t with _ | t
    · simp [coeff_X_pow_mul', bpc]
    · rw [coeff_X_pow_mul', if_pos (by omega), show t + 1 + 1 - 2 = t by omega, coeff_derivative, bp_coeff n (t + 1)]
      push_cast; ring

theorem bpc_high : ∀ n t, n + 2 ≤ t → bpc n t = 0
  | 0, t, h => by simp [bpc]; omega
  | n + 1, 0, h => by omega
  | n + 1, t + 1, h => by
    rw [bpc, bpc_high n (t + 1) (by omega), bpc_high n t (by omega)]; ring

theorem bp_natDegree (n : ℕ) : (bp n).natDegree < n + 2 := by
  have : (bp n).natDegree ≤ n + 1 :=
    natDegree_le_iff_coeff_eq_zero.2 fun N hN => by rw [bp_coeff]; exact bpc_high n N (by omega)
  omega

theorem bp_eval (n : ℕ) (x : ℝ) :
    (bp n).eval₂ (Int.castRingHom ℝ) x = ∑ t ∈ range (n + 2), (bpc n t : ℝ) * x ^ t := by
  rw [eval₂_eq_sum_range' (Int.castRingHom ℝ) (bp_natDegree n)]
  exact sum_congr rfl fun t _ => by rw [bp_coeff]; rfl


/-! ### Taylor coefficients at a dyadic point -/

/-- The integer numerator of `c_{n+1}(a/2^Q)`. -/
def cint (Q a n : ℕ) : ℤ := ∑ t ∈ range (n + 2), bpc n t * (a : ℤ) ^ t * 2 ^ (Q * (n + 1 - t))

theorem bp_eval_dyadic (Q a n : ℕ) :
    (bp n).eval₂ (Int.castRingHom ℝ) ((a : ℝ) / 2 ^ Q) = (cint Q a n : ℝ) / 2 ^ (Q * (n + 1)) := by
  rw [bp_eval, cint, Int.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_range] at ht
  have hQ : (2 : ℝ) ^ (Q * (n + 1)) = 2 ^ (Q * t) * 2 ^ (Q * (n + 1 - t)) := by
    rw [← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)]
  rw [hQ, div_pow, ← pow_mul]
  push_cast
  field_simp

/-- **The Taylor coefficient at a dyadic point** in `(0, 1)`. -/
theorem taylorCoeff_dyadic {Q a : ℕ} (h0 : 0 < a) (h1 : a < 2 ^ Q) (n : ℕ) :
    taylorCoeff (n + 1) ((a : ℝ) / 2 ^ Q) =
      Complex.I ^ (n + 1) * (((cint Q a n : ℝ) / (2 ^ (Q * (n + 1)) * (n + 1).factorial) : ℝ) : ℂ) := by
  have hl0 : (0 : ℝ) < (a : ℝ) / 2 ^ Q := by positivity
  have hl1 : (a : ℝ) / 2 ^ Q < 1 := by
    rw [div_lt_one (by positivity)]; exact_mod_cast h1
  rw [taylorCoeff_poly hl0 hl1 n, bp_eval_dyadic]
  push_cast
  ring

/-! ### Edge covariances -/

theorem covL_edge_eq {m : ℕ} (S : Matrix (Fin m) (Fin m) ℝ) {p q : Fin m × Fin m} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    covL S (edgeF p) (edgeF q) = ((S p.1 q.1 + S p.1 q.2 + S p.2 q.1 + S p.2 q.2 : ℝ) : ℂ) := by
  classical
  unfold covL edgeF
  have hs : ∀ (g : Fin m → ℂ) (r : Fin m × Fin m), r.1 ≠ r.2 →
      ∑ j, (if j = r.1 ∨ j = r.2 then (1 : ℂ) else 0) * g j = g r.1 + g r.2 := by
    intro g r hr
    rw [← Finset.add_sum_erase _ _ (mem_univ r.1), ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨hr.symm, mem_univ r.2⟩)]
    rw [Finset.sum_eq_zero fun x hx => by
      have h1 := ne_of_mem_erase hx
      have h2 := ne_of_mem_erase (mem_of_mem_erase hx)
      rw [if_neg (by tauto), zero_mul]]
    simp
  have e1 : ∀ j, ∑ k, (if j = p.1 ∨ j = p.2 then (1 : ℂ) else 0) * (S j k : ℂ) * (if k = q.1 ∨ k = q.2 then 1 else 0) =
      (if j = p.1 ∨ j = p.2 then (1 : ℂ) else 0) * ((S j q.1 : ℂ) + (S j q.2 : ℂ)) := by
    intro j
    rw [← hs (fun k => (S j k : ℂ)) q hq, Finset.mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp_rw [e1]
  rw [hs (fun j => (S j q.1 : ℂ) + (S j q.2 : ℂ)) p hp]
  push_cast; ring


/-! ### Wick sums of a term tuple under a scaled integer matrix -/

/-- The integer edge covariances of the slots of a term tuple. -/
def cvI {m : ℕ} (A : Fin m → Fin m → ℤ) (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m)) (z y : ℕ) : ℤ :=
  if hz : z / (ℓ₀ + 1) < s then
    if hy : y / (ℓ₀ + 1) < s then
      A (f ⟨_, hz⟩).2.1 (f ⟨_, hy⟩).2.1 + A (f ⟨_, hz⟩).2.1 (f ⟨_, hy⟩).2.2 +
        A (f ⟨_, hz⟩).2.2 (f ⟨_, hy⟩).2.1 + A (f ⟨_, hz⟩).2.2 (f ⟨_, hy⟩).2.2
    else 0
  else 0

/-- The real matrix of an integer matrix. -/
def matR {m : ℕ} (A : Fin m → Fin m → ℤ) : Matrix (Fin m) (Fin m) ℝ := fun j k => (A j k : ℝ)

theorem covL_smul {m : ℕ} (c : ℝ) (S : Matrix (Fin m) (Fin m) ℝ) (a b : Fin m → ℂ) :
    covL (c • S) a b = (c : ℂ) * covL S a b := by
  unfold covL
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  push_cast; ring

theorem covL_bOf {m : ℕ} (A : Fin m → Fin m → ℤ) (c : ℝ) (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m))
    (hf : ∀ i, (f i).2.1 ≠ (f i).2.2) (z y : ℕ) :
    covL (c • matR A) (bOf ℓ₀ s f z) (bOf ℓ₀ s f y) = (c : ℂ) * ((cvI A ℓ₀ s f z y : ℤ) : ℂ) := by
  rw [covL_smul]
  congr 1
  unfold bOf cvI
  split_ifs with hz hy
  all_goals first
    | (rw [covL_edge_eq _ (hf _) (hf _)]; simp [matR])
    | simp [covL]

/-- **Wick sums of a term tuple** under `c · A`. -/
theorem wickF_tuple {m : ℕ} (A : Fin m → Fin m → ℤ) (c : ℝ) (ℓ₀ s : ℕ) (f : Fin s → ℕ × (Fin m × Fin m))
    (hf : ∀ i, (f i).2.1 ≠ (f i).2.2) (Z : Finset ℕ) :
    wickF (c • matR A) (bOf ℓ₀ s f) Z = (c : ℂ) ^ (Z.card / 2) * ((wickC (cvI A ℓ₀ s f) Z : ℤ) : ℂ) := by
  rw [wickF_eq_wickC]
  have e : (fun z y => covL (c • matR A) (bOf ℓ₀ s f z) (bOf ℓ₀ s f y)) =
      fun z y => (c : ℂ) * (Int.castRingHom ℂ) (cvI A ℓ₀ s f z y) := by
    funext z y; rw [covL_bOf A c ℓ₀ s f hf]; rfl
  rw [e, wickC_smul, ← wickC_map]
  rfl


/-! ### The moments in integer arithmetic -/

theorem re_I_pow_mul (L : ℕ) (X : ℝ) :
    (Complex.I ^ L * (X : ℂ)).re = (if Even L then (-1 : ℝ) ^ (L / 2) else 0) * X := by
  obtain ⟨h, rfl | rfl⟩ := Nat.even_or_odd' L
  · rw [if_pos (even_two_mul h), pow_mul, Complex.I_sq, show 2 * h / 2 = h by omega]
    rw [show ((-1 : ℂ) ^ h) = (((-1 : ℝ) ^ h : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_re]
  · rw [if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one h)), zero_mul]
    have e : Complex.I ^ (2 * h + 1) * (X : ℂ) = (((-1 : ℝ) ^ h * X : ℝ) : ℂ) * Complex.I := by
      rw [pow_succ, pow_mul, Complex.I_sq]; push_cast; ring
    rw [e, Complex.re_ofReal_mul]; simp

/-- The integer numerators of the coefficients: `ρ(ℓ, jk) = cint(a_jk, ℓ − 1)`. -/
def ρc {m : ℕ} (Q : ℕ) (a : Fin m → Fin m → ℕ) (t : ℕ × (Fin m × Fin m)) : ℤ := cint Q (a t.2.1 t.2.2) (t.1 - 1)

/-- The dyadic logistic values `a_jk / 2^Q`. -/
noncomputable def ltD {m : ℕ} (Q : ℕ) (a : Fin m → Fin m → ℕ) : Fin m → Fin m → ℝ := fun j k => (a j k : ℝ) / 2 ^ Q

/-- **The integer numerator of the `s`-th moment.** -/
noncomputable def numMu {m : ℕ} (A : Fin m → Fin m → ℤ) (D : ℤ) (Q : ℕ) (a : Fin m → Fin m → ℕ) (ℓ₀ s : ℕ) : ℤ :=
  ∑ f ∈ Fintype.piFinset (fun _ : Fin s => termIdx m ℓ₀),
    if Even (∑ i, (f i).1) then
      (-1) ^ ((∑ i, (f i).1) / 2) * (∏ i, ρc Q a (f i)) * D ^ ((s * ℓ₀ - ∑ i, (f i).1) / 2) *
        (∏ i, (ℓ₀.descFactorial (ℓ₀ - (f i).1) : ℤ)) * wickC (cvI A ℓ₀ s f) (slotsOf ℓ₀ s f)
    else 0

theorem cT_dyadic {m : ℕ} {Q : ℕ} {a : Fin m → Fin m → ℕ} (ha : ∀ j k, 0 < a j k ∧ a j k < 2 ^ Q) (ℓ₀ : ℕ)
    {t : ℕ × (Fin m × Fin m)} (ht : t ∈ termIdx m ℓ₀) :
    Num.cT ℓ₀ (ltD Q a) t = Complex.I ^ t.1 * (((ρc Q a t : ℝ) / (2 ^ (Q * t.1) * t.1.factorial) : ℝ) : ℂ) := by
  unfold termIdx at ht
  rw [mem_product, mem_Icc] at ht
  obtain ⟨⟨h3, hℓ⟩, -⟩ := ht
  unfold Num.cT
  rw [if_pos ⟨by omega, hℓ⟩]
  obtain ⟨n, hn⟩ : ∃ n, t.1 = n + 1 := ⟨t.1 - 1, by omega⟩
  unfold ltD ρc
  rw [hn, taylorCoeff_dyadic (ha _ _).1 (ha _ _).2 n, show n + 1 - 1 = n by omega]

/-- **The moments in exact arithmetic**: with `Ŝ = (2^{2Q}/D) · A` and dyadic logistic values `a/2^Q`, the real part
of `E[R^s]` is `numMu / (D^{ℓ₀/2} ℓ₀!)^s`. -/
theorem momF_exact {m : ℕ} (A : Fin m → Fin m → ℤ) {D : ℤ} (hD : D ≠ 0) {Q : ℕ} {a : Fin m → Fin m → ℕ}
    (ha : ∀ j k, 0 < a j k ∧ a j k < 2 ^ Q) {ℓ₀ : ℕ} (hℓ₀ : Even ℓ₀) (s : ℕ) :
    (momF (((2 : ℝ) ^ (2 * Q) / D) • matR A) (Num.cT ℓ₀ (ltD Q a)) ℓ₀ s).re =
      (numMu A D Q a ℓ₀ s : ℝ) / ((D : ℝ) ^ (ℓ₀ / 2) * ℓ₀.factorial) ^ s := by
  unfold momF numMu
  rw [Complex.re_sum, Int.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun f hf => ?_
  have hmem : ∀ i, f i ∈ termIdx m ℓ₀ := Fintype.mem_piFinset.1 hf
  have hbd : ∀ i, 3 ≤ (f i).1 ∧ (f i).1 ≤ ℓ₀ := fun i => by
    have := hmem i; unfold termIdx at this; rw [mem_product, mem_Icc] at this; exact this.1
  have hne : ∀ i, (f i).2.1 ≠ (f i).2.2 := fun i => by
    have := hmem i; unfold termIdx at this; rw [mem_product, mem_filter] at this; exact this.2.2.ne
  set L := ∑ i, (f i).1 with hL
  have hcard : (slotsOf ℓ₀ s f).card = L := card_slotsOf ℓ₀ s f fun i => (hbd i).2
  have hLs : L ≤ s * ℓ₀ := by
    rw [hL]
    calc ∑ i, (f i).1 ≤ ∑ _i : Fin s, ℓ₀ := sum_le_sum fun i _ => (hbd i).2
      _ = s * ℓ₀ := by simp
  rw [wickF_tuple A _ ℓ₀ s f hne, hcard, prod_congr rfl fun i _ => cT_dyadic ha ℓ₀ (hmem i), prod_mul_distrib,
    prod_pow_eq_pow_sum, ← hL]
  set W := wickC (cvI A ℓ₀ s f) (slotsOf ℓ₀ s f)
  have hX : Complex.I ^ L * (∏ i, ((((ρc Q a (f i) : ℝ) / (2 ^ (Q * (f i).1) * (f i).1.factorial) : ℝ)) : ℂ)) *
      ((((2 : ℝ) ^ (2 * Q) / D : ℝ) : ℂ) ^ (L / 2) * ((W : ℤ) : ℂ)) =
      Complex.I ^ L * ((((∏ i, (ρc Q a (f i) : ℝ) / (2 ^ (Q * (f i).1) * (f i).1.factorial)) *
        ((2 : ℝ) ^ (2 * Q) / D) ^ (L / 2) * (W : ℝ) : ℝ)) : ℂ) := by
    push_cast; ring
  rw [hX, re_I_pow_mul]
  split_ifs with hev
  · obtain ⟨h, hh⟩ := hev
    have hL2 : L / 2 = h := by omega
    obtain ⟨g, hg⟩ := hℓ₀
    have hsg : s * ℓ₀ = 2 * (s * g) := by rw [hg]; ring
    have hsℓ : (s * ℓ₀ - L) / 2 = s * g - h := by omega
    have hℓ2 : ℓ₀ / 2 = g := by omega
    rw [hL2, hsℓ, hℓ2]
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD
    have hfac : ∀ i, ((f i).1.factorial : ℝ) * (ℓ₀.descFactorial (ℓ₀ - (f i).1) : ℝ) = ℓ₀.factorial := by
      intro i
      have := Nat.factorial_mul_descFactorial (show ℓ₀ - (f i).1 ≤ ℓ₀ by omega)
      rw [show ℓ₀ - (ℓ₀ - (f i).1) = (f i).1 by have := (hbd i).2; omega] at this
      exact_mod_cast this
    have hpf : (∏ i, ((f i).1.factorial : ℝ)) * (∏ i, (ℓ₀.descFactorial (ℓ₀ - (f i).1) : ℝ)) =
        (ℓ₀.factorial : ℝ) ^ s := by
      rw [← prod_mul_distrib, prod_congr rfl fun i _ => hfac i]; simp
    have h2 : (∏ i, (2 : ℝ) ^ (Q * (f i).1)) = 2 ^ (2 * Q * h) := by
      rw [prod_pow_eq_pow_sum, ← Finset.mul_sum, ← hL, hh]; ring_nf
    have hDp : (D : ℝ) ^ (g * s) = (D : ℝ) ^ h * (D : ℝ) ^ (s * g - h) := by
      rw [← pow_add]; congr 1; rw [mul_comm g s]; omega
    have hprod : (∏ i, ((ρc Q a (f i) : ℝ) / (2 ^ (Q * (f i).1) * ((f i).1.factorial : ℝ)))) =
        (∏ i, (ρc Q a (f i) : ℝ)) / (2 ^ (2 * Q * h) * ∏ i, ((f i).1.factorial : ℝ)) := by
      rw [prod_div_distrib, prod_mul_distrib, h2]
    rw [hprod]
    push_cast
    rw [mul_pow, ← pow_mul, hDp, ← hpf, div_pow, ← pow_mul]
    have hF : (∏ i, ((f i).1.factorial : ℝ)) ≠ 0 := prod_ne_zero_iff.2 fun i _ => by positivity
    have hE : (∏ i, (ℓ₀.descFactorial (ℓ₀ - (f i).1) : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => by
        have := Nat.descFactorial_pos.2 (show ℓ₀ - (f i).1 ≤ ℓ₀ by omega); exact_mod_cast this.ne'
    field_simp
  · simp


/-! ### Cumulants and the exponent in integer arithmetic -/

/-- The cumulant recursion over the integers. -/
def cumZ (μ : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | r + 1 => μ (r + 1) - ∑ s : Fin r, (Nat.choose r s : ℤ) * cumZ μ (s + 1) * μ (r - s)
termination_by r => r
decreasing_by omega

/-- **Cumulants are homogeneous**: moments `μ_s / c^s` have cumulants `κ_r / c^r`. -/
theorem cumulant_scale (μ : ℕ → ℤ) (c : ℝ) (hc : c ≠ 0) :
    ∀ r, cumulant (fun s => (((μ s : ℝ) / c ^ s : ℝ) : ℂ)) r = (((cumZ μ r : ℝ) / c ^ r : ℝ) : ℂ) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    rcases r with _ | r
    · simp [cumulant, cumZ]
    · rw [cumulant, cumZ]
      have e : ∀ s : Fin r, (Nat.choose r s : ℂ) * cumulant (fun s => (((μ s : ℝ) / c ^ s : ℝ) : ℂ)) (s + 1) *
          (((μ (r - s) : ℝ) / c ^ (r - s) : ℝ) : ℂ) =
          ((((Nat.choose r s : ℤ) * cumZ μ (s + 1) * μ (r - s) : ℤ) : ℝ) / c ^ (r + 1) : ℝ) := by
        intro s
        rw [ih (s + 1) (by omega)]
        have hp : c ^ (r + 1) = c ^ ((s : ℕ) + 1) * c ^ (r - s) := by
          rw [← pow_add]; congr 1; omega
        rw [hp]
        push_cast
        field_simp
      simp_rw [e]
      push_cast
      rw [← Finset.sum_div, ← sub_div]

/-- The integer denominator `D^{ℓ₀/2} ℓ₀!` of the moments. -/
def denM (D : ℤ) (ℓ₀ : ℕ) : ℤ := D ^ (ℓ₀ / 2) * ℓ₀.factorial

/-- **The integer numerator of the exponent.** -/
noncomputable def numE {m : ℕ} (A : Fin m → Fin m → ℤ) (D : ℤ) (Q : ℕ) (a : Fin m → Fin m → ℕ) (ℓ₀ r₀ : ℕ) : ℤ :=
  ∑ r ∈ Icc 1 r₀, cumZ (numMu A D Q a ℓ₀) r * denM D ℓ₀ ^ (r₀ - r) * (r₀.descFactorial (r₀ - r) : ℤ)

/-- The integer denominator of the exponent. -/
def denE (D : ℤ) (ℓ₀ r₀ : ℕ) : ℤ := denM D ℓ₀ ^ r₀ * r₀.factorial

theorem denE_ne {D : ℤ} (hD : D ≠ 0) (ℓ₀ r₀ : ℕ) : denE D ℓ₀ r₀ ≠ 0 := by
  unfold denE denM; positivity

/-- **The exponent in exact arithmetic**: `Σ_{r ≤ r₀} κ_r / r! = numE / denE`. -/
theorem expoT_exact {m : ℕ} (A : Fin m → Fin m → ℤ) {D : ℤ} (hD : D ≠ 0) {Q : ℕ} {a : Fin m → Fin m → ℕ}
    (ha : ∀ j k, 0 < a j k ∧ a j k < 2 ^ Q) {ℓ₀ : ℕ} (hℓ₀ : Even ℓ₀) (r₀ : ℕ) :
    Num.expoT (((2 : ℝ) ^ (2 * Q) / D) • matR A) (ltD Q a) ℓ₀ r₀ =
      (numE A D Q a ℓ₀ r₀ : ℝ) / (denE D ℓ₀ r₀ : ℝ) := by
  unfold Num.expoT
  have hden : ((denM D ℓ₀ : ℤ) : ℝ) ≠ 0 := by unfold denM; push_cast; positivity
  have hμ : (fun s => (((momF (((2 : ℝ) ^ (2 * Q) / D) • matR A) (Num.cT ℓ₀ (ltD Q a)) ℓ₀ s).re : ℝ) : ℂ)) =
      fun s => ((((numMu A D Q a ℓ₀ s : ℤ) : ℝ) / ((denM D ℓ₀ : ℤ) : ℝ) ^ s : ℝ) : ℂ) := by
    funext s; rw [momF_exact A hD ha hℓ₀ s]; unfold denM; push_cast; rfl
  rw [hμ]
  simp_rw [cumulant_scale _ _ hden, Complex.ofReal_re]
  unfold numE denE
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [mem_Icc] at hr
  have hf : (r.factorial : ℝ) * (r₀.descFactorial (r₀ - r) : ℝ) = r₀.factorial := by
    have := Nat.factorial_mul_descFactorial (show r₀ - r ≤ r₀ by omega)
    rw [show r₀ - (r₀ - r) = r by omega] at this
    exact_mod_cast this
  have hp : ((denM D ℓ₀ : ℤ) : ℝ) ^ r₀ = ((denM D ℓ₀ : ℤ) : ℝ) ^ r * ((denM D ℓ₀ : ℤ) : ℝ) ^ (r₀ - r) := by
    rw [← pow_add]; congr 1; omega
  have hd : (r₀.descFactorial (r₀ - r) : ℝ) ≠ 0 := by
    have := Nat.descFactorial_pos.2 (show r₀ - r ≤ r₀ by omega); exact_mod_cast this.ne'
  rw [hp, ← hf]
  unfold denM at *
  push_cast at *
  field_simp


/-! ### The covariance from the bordering output -/

/-- The scaled weights `2^{2Q} λ̃(1 − λ̃) = a (2^Q − a)`. -/
def wI {m : ℕ} (Q : ℕ) (a : Fin m → Fin m → ℕ) (j k : Fin m) : ℤ := (a j k : ℤ) * (2 ^ Q - a j k)

/-- The scaled signless Laplacian, as a table. -/
def NI {m : ℕ} (Q : ℕ) (a : Fin m → Fin m → ℕ) (j k : ℕ) : ℤ :=
  if hj : j < m then
    if hk : k < m then
      if j = k then ∑ l ∈ univ.erase (⟨j, hj⟩ : Fin m), wI Q a ⟨j, hj⟩ l else wI Q a ⟨j, hj⟩ ⟨k, hk⟩
    else 0
  else 0

theorem slap_ltD {m : ℕ} (Q : ℕ) (a : Fin m → Fin m → ℕ) :
    slap (fun j k => ltD Q a j k * (1 - ltD Q a j k)) =
      ((1 : ℝ) / 2 ^ (2 * Q)) • (Int.castRingHom ℝ).mapMatrix (Border.lead (NI Q a) m) := by
  ext j k
  simp only [slap, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply, Border.lead,
    Matrix.of_apply, NI, dif_pos j.2, dif_pos k.2, Fin.eta, Int.coe_castRingHom]
  have hw : ∀ j l : Fin m, ltD Q a j l * (1 - ltD Q a j l) = (1 / 2 ^ (2 * Q)) * ((wI Q a j l : ℤ) : ℝ) := by
    intro j l
    unfold ltD wI
    push_cast
    field_simp
    ring
  by_cases h : j = k
  · subst h
    rw [if_pos rfl, if_pos rfl]
    simp_rw [hw]
    rw [← Finset.mul_sum]
    push_cast; rfl
  · rw [if_neg h, if_neg (fun e => h (Fin.ext e)), hw]

theorem slap_posDef {m : ℕ} (hm : 3 ≤ m) (w : Fin m → Fin m → ℝ) (hsymm : ∀ j k, w j k = w k j)
    (hpos : ∀ j k, j ≠ k → 0 < w j k) : (slap w).PosDef := by
  have hsym : (slap w).IsHermitian := by
    ext j k
    simp only [Matrix.conjTranspose_apply, star_trivial, slap]
    by_cases h : j = k
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), hsymm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun x hx => ?_
  have hq : dotProduct (star x) (Matrix.mulVec (slap w) x) =
      (1 / 2) * ∑ j, ∑ k ∈ univ.erase j, w j k * (x j + x k) ^ 2 := by
    rw [← MVAux.quad_form w hsymm x]; simp [dotProduct]
  rw [hq]
  -- a pair with `x_j + x_k ≠ 0`
  obtain ⟨j, k, hjk, hne⟩ : ∃ j k : Fin m, j ≠ k ∧ x j + x k ≠ 0 := by
    by_contra hc
    push_neg at hc
    apply hx
    funext i
    obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ i := ⟨if (i : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩, by
      split_ifs with h0
      · intro e; rw [← e] at h0; simp at h0
      · intro e; rw [← e] at h0; simp at h0⟩
    obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin m, k ≠ i ∧ k ≠ j := by
      have hc3 : ({i, j} : Finset (Fin m)).card < Fintype.card (Fin m) := by
        rw [Fintype.card_fin]; exact (card_le_two).trans_lt (by omega)
      obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card (s := {i, j}) (t := univ) (by simpa using hc3)
      simp only [mem_insert, mem_singleton, not_or] at hk
      exact ⟨k, hk.1, hk.2⟩
    have h1 := hc i j (Ne.symm hj)
    have h2 := hc i k (Ne.symm hk1)
    have h3 := hc j k (Ne.symm hk2)
    simp only [Pi.zero_apply]
    linarith
  have hterm : 0 < w j k * (x j + x k) ^ 2 := mul_pos (hpos j k hjk) (by positivity)
  have hsum : w j k * (x j + x k) ^ 2 ≤ ∑ j, ∑ k ∈ univ.erase j, w j k * (x j + x k) ^ 2 := by
    have hin : ∀ j' : Fin m, 0 ≤ ∑ k ∈ univ.erase j', w j' k * (x j' + x k) ^ 2 := fun j' =>
      sum_nonneg fun k hk => mul_nonneg (le_of_lt (hpos j' k (Ne.symm (ne_of_mem_erase hk)))) (sq_nonneg _)
    calc w j k * (x j + x k) ^ 2 ≤ ∑ k' ∈ univ.erase j, w j k' * (x j + x k') ^ 2 :=
          single_le_sum (f := fun k' => w j k' * (x j + x k') ^ 2)
            (fun k' hk' => mul_nonneg (le_of_lt (hpos j k' (Ne.symm (ne_of_mem_erase hk')))) (sq_nonneg _))
            (mem_erase.2 ⟨Ne.symm hjk, mem_univ _⟩)
      _ ≤ _ := single_le_sum (f := fun j' => ∑ k ∈ univ.erase j', w j' k * (x j' + x k) ^ 2) (fun j' _ => hin j')
            (mem_univ j)
  linarith


theorem lead_NI {m : ℕ} (Q : ℕ) (a : Fin m → Fin m → ℕ) :
    (Int.castRingHom ℝ).mapMatrix (Border.lead (NI Q a) m) = slap (fun j k => (wI Q a j k : ℝ)) := by
  ext j k
  simp only [slap, RingHom.mapMatrix_apply, Matrix.map_apply, Border.lead, Matrix.of_apply, NI, dif_pos j.2,
    dif_pos k.2, Fin.eta, Int.coe_castRingHom]
  by_cases h : j = k
  · subst h; rw [if_pos rfl, if_pos rfl]; push_cast; rfl
  · rw [if_neg h, if_neg (fun e => h (Fin.ext e))]

theorem wI_pos {m : ℕ} {Q : ℕ} {a : Fin m → Fin m → ℕ} (ha : ∀ j k, 0 < a j k ∧ a j k < 2 ^ Q) (j k : Fin m) :
    0 < wI Q a j k := by
  unfold wI
  have h1 := (ha j k).1
  have h2 : (a j k : ℤ) < 2 ^ Q := by exact_mod_cast (ha j k).2
  have : (0 : ℤ) < a j k := by exact_mod_cast h1
  nlinarith

theorem lead_minor_ne {m : ℕ} (hm : 3 ≤ m) {Q : ℕ} {a : Fin m → Fin m → ℕ} (ha : ∀ j k, 0 < a j k ∧ a j k < 2 ^ Q)
    (hsym : ∀ j k, a j k = a k j) : ∀ k ≤ m, (Border.lead (NI Q a) k).det ≠ 0 := by
  intro k hk
  have hPD : ((Int.castRingHom ℝ).mapMatrix (Border.lead (NI Q a) m)).PosDef := by
    rw [lead_NI]
    refine slap_posDef hm _ (fun j k => by unfold wI; rw [hsym]) fun j k _ => ?_
    exact_mod_cast wI_pos ha j k
  have hsub : (Int.castRingHom ℝ).mapMatrix (Border.lead (NI Q a) k) =
      ((Int.castRingHom ℝ).mapMatrix (Border.lead (NI Q a) m)).submatrix (Fin.castLE hk) (Fin.castLE hk) := by
    ext i j; rfl
  have hpos := (hPD.submatrix (Fin.castLE_injective hk)).det_pos
  rw [← hsub, ← RingHom.map_det] at hpos
  intro h0
  rw [h0, map_zero] at hpos
  exact lt_irrefl _ hpos

/-- **The covariance and determinant from the bordering output.** -/
theorem cov_exact {m : ℕ} (hm : 3 ≤ m) {Q : ℕ} {a : Fin m → Fin m → ℕ} (ha : ∀ j k, 0 < a j k ∧ a j k < 2 ^ Q)
    (hsym : ∀ j k, a j k = a k j) :
    0 < (Border.bord (NI Q a) m).1 ∧
      (slap (fun j k => ltD Q a j k * (1 - ltD Q a j k)))⁻¹ =
        ((2 : ℝ) ^ (2 * Q) / (Border.bord (NI Q a) m).1) • matR (fun j k => (Border.bord (NI Q a) m).2 j k) ∧
      (slap (fun j k => ltD Q a j k * (1 - ltD Q a j k))).det =
        ((Border.bord (NI Q a) m).1 : ℝ) / 2 ^ (2 * Q * m) := by
  obtain ⟨hD, hAd⟩ := Border.bord_spec (NI Q a) m (lead_minor_ne hm ha hsym)
  set Nr := (Int.castRingHom ℝ).mapMatrix (Border.lead (NI Q a) m) with hNr
  have hPD : Nr.PosDef := by
    rw [hNr, lead_NI]
    refine slap_posDef hm _ (fun j k => by unfold wI; rw [hsym]) fun j k _ => ?_
    exact_mod_cast wI_pos ha j k
  have hdetNr : Nr.det = ((Border.bord (NI Q a) m).1 : ℝ) := by rw [hNr, ← RingHom.map_det, hD]; rfl
  have hDpos : 0 < (Border.bord (NI Q a) m).1 := by
    have := hPD.det_pos; rw [hdetNr] at this; exact_mod_cast this
  have hadj : matR (fun j k => (Border.bord (NI Q a) m).2 j k) = Nr.adjugate := by
    rw [hNr, ← RingHom.map_adjugate]
    ext j k
    simp only [matR, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom]
    rw [hAd j k j.2 k.2]
  have hslap : slap (fun j k => ltD Q a j k * (1 - ltD Q a j k)) = ((1 : ℝ) / 2 ^ (2 * Q)) • Nr := slap_ltD Q a
  have hD0 : ((Border.bord (NI Q a) m).1 : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
  refine ⟨hDpos, ?_, ?_⟩
  · rw [hslap]
    refine Matrix.inv_eq_left_inv ?_
    rw [hadj, Matrix.smul_mul, Matrix.mul_smul, Matrix.adjugate_mul, hdetNr, smul_smul, smul_smul]
    have : (2 : ℝ) ^ (2 * Q) / ((Border.bord (NI Q a) m).1 : ℝ) * (1 / 2 ^ (2 * Q)) *
        ((Border.bord (NI Q a) m).1 : ℝ) = 1 := by field_simp
    rw [this, one_smul]
  · rw [hslap, Matrix.det_smul, hdetNr, Fintype.card_fin, div_pow, one_pow, ← pow_mul]
    ring

end CumAux

end RegularSampling.IM
