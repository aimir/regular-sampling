/-
  Proofs of MV (full_proof.md II.3) and of uniqueness of the β-model solution on `K_m`.
  * Secant weights: `λ(s + d) − λ(s) = w·d` with `w = λ′(ξ)` for some `ξ` between `s` and `s + d` (mean value theorem),
    so `F(x + u) − F(x) = Q_w u` for the weighted signless Laplacian `Q_w = slap w`.
  * `uᵀ Q_w u = ½ Σ_{j≠k} w_jk (u_j + u_k)² ≥ w̲ (m − 2) ‖u‖₂²`: this gives uniqueness, and strong monotonicity of `F`.
  * Existence (instead of the implicit-function continuation): `F` is the gradient of the convex potential
    `Φ(x) = ½ Σ_{j≠k} log(1 + e^{x_j + x_k})`. A minimiser of `Φ(x₀ + u) − ⟨t, u⟩` over a Euclidean ball satisfies
    Minty's inequality, which with strong monotonicity puts it in the interior, where it solves `F(x₀ + u) = t`.
    Finitely many such steps of size `Δ/N` reach `F(β) + Δ`, and QINV bounds every intermediate solution.
-/
import RegularSampling.Analysis.IMDefs
import RegularSampling.Analysis.Qinv

namespace RegularSampling.IM

open Finset

variable {m : ℕ}

/-- The β-model degree map on `K_m`: `F_j(β) = Σ_{k ≠ j} λ(β_j + β_k)`. -/
noncomputable def degMap (β : Fin m → ℝ) (j : Fin m) : ℝ := ∑ k ∈ Finset.univ.erase j, logistic (β j + β k)

/-- `w(x) = λ′(x) = λ(x)(1 − λ(x))`. -/
noncomputable def logisticDeriv (x : ℝ) : ℝ := logistic x * (1 - logistic x)

/-! ### The logistic function -/

theorem logistic_pos' (x : ℝ) : 0 < logistic x := by unfold logistic; positivity

theorem one_sub_logistic (x : ℝ) : 1 - logistic x = logistic (-x) := by
  unfold logistic
  rw [Real.exp_neg]
  field_simp
  ring

theorem logistic_logit {l : ℝ} (h0 : 0 < l) (h1 : l < 1) : logistic (Real.log (l / (1 - l))) = l := by
  unfold logistic
  rw [Real.exp_log (div_pos h0 (by linarith))]
  have : (1 - l) ≠ 0 := by linarith
  field_simp
  ring

/-- `λ(x + t) ≤ e^{|t|} λ(x)`. -/
theorem logistic_add_le (x t : ℝ) : logistic (x + t) ≤ Real.exp |t| * logistic x := by
  unfold logistic
  have h1 : 0 < 1 + Real.exp (x + t) := by positivity
  have h2 : 0 < 1 + Real.exp x := by positivity
  rw [← mul_div_assoc, div_le_div_iff₀ h1 h2, Real.exp_add]
  have hx := Real.exp_pos x
  have ht' := Real.exp_pos t
  have e1 : Real.exp t ≤ Real.exp |t| := Real.exp_le_exp.2 (le_abs_self t)
  have e3 : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
  have ha : Real.exp x * Real.exp t ≤ Real.exp x * Real.exp |t| := mul_le_mul_of_nonneg_left e1 hx.le
  have hb : Real.exp x * Real.exp x * Real.exp t * 1 ≤ Real.exp x * Real.exp x * Real.exp t * Real.exp |t| :=
    mul_le_mul_of_nonneg_left e3 (by positivity)
  nlinarith

/-- `λ(x + t) ≥ e^{−|t|} λ(x)`. -/
theorem le_logistic_add (x t : ℝ) : Real.exp (-|t|) * logistic x ≤ logistic (x + t) := by
  have h := logistic_add_le (x + t) (-t)
  rw [show x + t + -t = x by ring, abs_neg] at h
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  exact h

/-- `logisticDeriv` within `2` of `x₀` is within `e^{±4}` of `λ(x₀)(1 − λ(x₀))`. -/
theorem logisticDeriv_near (x₀ x : ℝ) (hx : |x - x₀| ≤ 2) :
    Real.exp (-4) * (logistic x₀ * (1 - logistic x₀)) ≤ logisticDeriv x ∧
      logisticDeriv x ≤ Real.exp 4 * (logistic x₀ * (1 - logistic x₀)) := by
  unfold logisticDeriv
  have hx' : x = x₀ + (x - x₀) := by ring
  set t := x - x₀ with ht
  have a1 := logistic_add_le x₀ t
  have a2 := le_logistic_add x₀ t
  have b1 := logistic_add_le (-x₀) (-t)
  have b2 := le_logistic_add (-x₀) (-t)
  rw [abs_neg] at b1 b2
  rw [← one_sub_logistic, show -x₀ + -t = -(x₀ + t) by ring, ← one_sub_logistic] at b1 b2
  rw [hx']
  have p0 := logistic_pos' x₀
  have q0 : 0 < 1 - logistic x₀ := by rw [one_sub_logistic]; exact logistic_pos' _
  have p1 := logistic_pos' (x₀ + t)
  have q1 : 0 < 1 - logistic (x₀ + t) := by rw [one_sub_logistic]; exact logistic_pos' _
  have e1 : Real.exp |t| ≤ Real.exp 2 := Real.exp_le_exp.2 hx
  have e2 : Real.exp (-2) ≤ Real.exp (-|t|) := Real.exp_le_exp.2 (by linarith)
  have e4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have e4' : Real.exp (-4) = Real.exp (-2) * Real.exp (-2) := by rw [← Real.exp_add]; norm_num
  constructor
  · calc Real.exp (-4) * (logistic x₀ * (1 - logistic x₀))
        = (Real.exp (-2) * logistic x₀) * (Real.exp (-2) * (1 - logistic x₀)) := by rw [e4']; ring
      _ ≤ (Real.exp (-|t|) * logistic x₀) * (Real.exp (-|t|) * (1 - logistic x₀)) := by gcongr
      _ ≤ logistic (x₀ + t) * (1 - logistic (x₀ + t)) := by
          apply mul_le_mul a2 b2 (by positivity) p1.le
  · calc logistic (x₀ + t) * (1 - logistic (x₀ + t))
        ≤ (Real.exp |t| * logistic x₀) * (Real.exp |t| * (1 - logistic x₀)) :=
          mul_le_mul a1 b1 q1.le (by positivity)
      _ ≤ (Real.exp 2 * logistic x₀) * (Real.exp 2 * (1 - logistic x₀)) := by gcongr
      _ = Real.exp 4 * (logistic x₀ * (1 - logistic x₀)) := by rw [e4]; ring

namespace MVAux

/-! ### The logistic function and its secants -/

theorem logistic_eq (x : ℝ) : logistic x = Real.exp x / (1 + Real.exp x) := rfl

theorem logisticDeriv_eq (x : ℝ) : logisticDeriv x = Real.exp x / (1 + Real.exp x) ^ 2 := by
  unfold logisticDeriv logistic
  have h : (1 + Real.exp x) ≠ 0 := by positivity
  field_simp
  ring

theorem logisticDeriv_pos (x : ℝ) : 0 < logisticDeriv x := by rw [logisticDeriv_eq]; positivity

theorem hasDerivAt_logistic (x : ℝ) : HasDerivAt logistic (logisticDeriv x) x := by
  have h1 : HasDerivAt (fun x => 1 + Real.exp x) (Real.exp x) x := (Real.hasDerivAt_exp x).const_add 1
  have h2 : HasDerivAt (fun y => Real.exp y / (1 + Real.exp y))
      ((Real.exp x * (1 + Real.exp x) - Real.exp x * Real.exp x) / (1 + Real.exp x) ^ 2) x :=
    (Real.hasDerivAt_exp x).div h1 (by positivity)
  have e : (Real.exp x * (1 + Real.exp x) - Real.exp x * Real.exp x) / (1 + Real.exp x) ^ 2 = logisticDeriv x := by
    rw [logisticDeriv_eq]; ring
  rw [e] at h2
  exact h2

theorem continuous_logistic : Continuous logistic := by
  unfold logistic
  exact Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun x => by positivity

/-- The secant slope of `λ` from `s` to `s + d` (`λ′(s)` if `d = 0`). -/
noncomputable def sec (s d : ℝ) : ℝ := if d = 0 then logisticDeriv s else (logistic (s + d) - logistic s) / d

theorem sec_mul (s d : ℝ) : logistic (s + d) - logistic s = sec s d * d := by
  unfold sec
  split_ifs with h
  · subst h; simp
  · field_simp

theorem sec_eq (s d : ℝ) : ∃ τ ∈ Set.Icc (0 : ℝ) 1, sec s d = logisticDeriv (s + τ * d) := by
  rcases lt_trichotomy d 0 with hd | hd | hd
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope logistic logisticDeriv (show s + d < s by linarith)
      continuous_logistic.continuousOn fun x _ => hasDerivAt_logistic x
    refine ⟨(c - s) / d, ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg_of_nonpos (by linarith [hc.2]) hd.le
    · rw [div_le_one_of_neg hd]; linarith [hc.1]
    · unfold sec
      rw [if_neg hd.ne, div_mul_cancel₀ _ hd.ne, show s + (c - s) = c by ring, hc', show s - (s + d) = -d by ring,
        div_neg, ← neg_div, neg_sub]
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by unfold sec; simp [hd]⟩
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope logistic logisticDeriv (show s < s + d by linarith)
      continuous_logistic.continuousOn fun x _ => hasDerivAt_logistic x
    refine ⟨(c - s) / d, ⟨div_nonneg (by linarith [hc.1]) hd.le, ?_⟩, ?_⟩
    · rw [div_le_one hd]; linarith [hc.2]
    · unfold sec
      rw [if_neg hd.ne', div_mul_cancel₀ _ hd.ne', show s + (c - s) = c by ring, hc', show s + d - s = d by ring]

theorem sec_pos (s d : ℝ) : 0 < sec s d := by
  obtain ⟨τ, -, h⟩ := sec_eq s d
  rw [h]; exact logisticDeriv_pos _

/-! ### Secant weights and the weighted signless Laplacian -/

/-- Secant weights of `F` from `x` to `x + u`. -/
noncomputable def secW (x u : Fin m → ℝ) (j k : Fin m) : ℝ := sec (x j + x k) (u j + u k)

theorem secW_symm (x u : Fin m → ℝ) (j k : Fin m) : secW x u j k = secW x u k j := by
  unfold secW; rw [add_comm (x j), add_comm (u j)]

theorem slap_mulVec (w : Fin m → Fin m → ℝ) (u : Fin m → ℝ) (j : Fin m) :
    (slap w).mulVec u j = ∑ k ∈ univ.erase j, w j k * (u j + u k) := by
  simp only [Matrix.mulVec, dotProduct, slap]
  rw [← add_sum_erase _ _ (mem_univ j), if_pos rfl]
  have : ∑ x ∈ univ.erase j, (if j = x then ∑ l ∈ univ.erase j, w j l else w j x) * u x =
      ∑ x ∈ univ.erase j, w j x * u x :=
    sum_congr rfl fun x hx => by rw [if_neg (ne_of_mem_erase hx).symm]
  rw [this, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem degMap_sub (x u : Fin m → ℝ) (j : Fin m) :
    degMap (x + u) j - degMap x j = (slap (secW x u)).mulVec u j := by
  rw [slap_mulVec]
  unfold degMap
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply]
  rw [show x j + u j + (x k + u k) = (x j + x k) + (u j + u k) by ring, sec_mul]
  rfl

/-! ### The quadratic form -/

theorem sum_erase_comm (f : Fin m → Fin m → ℝ) :
    ∑ j, ∑ k ∈ univ.erase j, f j k = ∑ j, ∑ k ∈ univ.erase j, f k j := by
  have h : ∀ g : Fin m → Fin m → ℝ, ∑ j, ∑ k ∈ univ.erase j, g j k = ∑ j, ∑ k, if k = j then 0 else g j k := by
    intro g
    refine sum_congr rfl fun j _ => ?_
    rw [← add_sum_erase _ _ (mem_univ j), if_pos rfl, zero_add]
    exact sum_congr rfl fun k hk => by rw [if_neg (ne_of_mem_erase hk)]
  rw [h, h, sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases hjk : k = j
  · subst hjk; simp
  · rw [if_neg hjk, if_neg (Ne.symm hjk)]

/-- Symmetrisation: `Σ_{j≠k} f_jk (v_j + v_k) = 2 Σ_j v_j Σ_{k≠j} f_jk` for symmetric `f`. -/
theorem sum_symm (f : Fin m → Fin m → ℝ) (hf : ∀ j k, f j k = f k j) (v : Fin m → ℝ) :
    ∑ j, ∑ k ∈ univ.erase j, f j k * (v j + v k) = 2 * ∑ j, v j * ∑ k ∈ univ.erase j, f j k := by
  have h1 : ∑ j, ∑ k ∈ univ.erase j, f j k * v k = ∑ j, ∑ k ∈ univ.erase j, f j k * v j := by
    rw [sum_erase_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [hf]
  have h2 : ∑ j, ∑ k ∈ univ.erase j, f j k * (v j + v k) = 2 * ∑ j, ∑ k ∈ univ.erase j, f j k * v j := by
    simp only [mul_add, sum_add_distrib, h1]; ring
  rw [h2]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem quad_form (w : Fin m → Fin m → ℝ) (hsymm : ∀ j k, w j k = w k j) (u : Fin m → ℝ) :
    ∑ j, u j * (slap w).mulVec u j = (1 / 2) * ∑ j, ∑ k ∈ univ.erase j, w j k * (u j + u k) ^ 2 := by
  have h := sum_symm (fun j k => w j k * (u j + u k)) (fun j k => by rw [hsymm, add_comm (u j)]) u
  simp only [slap_mulVec]
  rw [show ∑ j, ∑ k ∈ univ.erase j, w j k * (u j + u k) ^ 2 =
      ∑ j, ∑ k ∈ univ.erase j, w j k * (u j + u k) * (u j + u k) from
    sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring, h]
  ring

theorem sum_sq_pairs (u : Fin m → ℝ) :
    ∑ j, ∑ k ∈ univ.erase j, (u j + u k) ^ 2 = 2 * ((m : ℝ) - 2) * ∑ j, u j ^ 2 + 2 * (∑ j, u j) ^ 2 := by
  have h : ∀ j, ∑ k ∈ univ.erase j, (u j + u k) ^ 2 = ∑ k, (u j + u k) ^ 2 - (2 * u j) ^ 2 := by
    intro j
    rw [← add_sum_erase _ _ (mem_univ j)]
    ring
  have e1 : ∀ j, ∑ k, (u j + u k) ^ 2 = (m : ℝ) * u j ^ 2 + 2 * u j * ∑ k, u k + ∑ k, u k ^ 2 := by
    intro j
    simp only [add_sq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  rw [sum_congr rfl fun j _ => h j, sum_sub_distrib, sum_congr rfl fun j _ => e1 j]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, ← mul_sum, ← sum_mul]
  ring

theorem quad_lower (w : Fin m → Fin m → ℝ) (hsymm : ∀ j k, w j k = w k j) (wlo : ℝ) (hwlo : 0 ≤ wlo)
    (hw : ∀ j k, j ≠ k → wlo ≤ w j k) (u : Fin m → ℝ) :
    wlo * ((m : ℝ) - 2) * ∑ j, u j ^ 2 ≤ ∑ j, u j * (slap w).mulVec u j := by
  rw [quad_form w hsymm]
  have h1 : ∑ j, ∑ k ∈ univ.erase j, wlo * (u j + u k) ^ 2 ≤
      ∑ j, ∑ k ∈ univ.erase j, w j k * (u j + u k) ^ 2 :=
    sum_le_sum fun j _ => sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_right (hw j k (ne_of_mem_erase hk).symm) (sq_nonneg _)
  simp only [← mul_sum] at h1
  rw [sum_sq_pairs] at h1
  nlinarith [sq_nonneg (∑ j, u j), mul_nonneg hwlo (sq_nonneg (∑ j, u j))]

/-! ### Uniqueness -/

theorem delta_complete' (y : Fin m → ℕ) (β : Fin m → ℝ) (j : Fin m) :
    delta (completeHost m) y β j = degMap β j - y j := by
  unfold delta degMap lam
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  ext k
  simp only [completeHost, mem_filter, mem_univ, true_and, mem_erase, decide_eq_true_eq, and_true]
  exact ne_comm

/-- `F` is injective on `K_m` (`m ≥ 3`): `uᵀ Q_w u = ½ Σ_{j≠k} w_jk (u_j + u_k)²` with `w > 0`, so `F(β + u) = F(β)`
forces `u_j + u_k = 0` for all `j ≠ k`, hence `u = 0`. -/
theorem degMap_inj (hm : 3 ≤ m) (β β' : Fin m → ℝ) (h : ∀ j, degMap β' j = degMap β j) : β' = β := by
  set u := β' - β with hu
  have hβ' : β' = β + u := by rw [hu]; abel
  have hQ : ∀ j, (slap (secW β u)).mulVec u j = 0 := fun j => by rw [← degMap_sub, ← hβ', h, sub_self]
  have hq := quad_form (secW β u) (secW_symm β u) u
  simp only [hQ, mul_zero, sum_const_zero] at hq
  have hnn : ∀ j k, 0 ≤ secW β u j k * (u j + u k) ^ 2 := fun j k => mul_nonneg (sec_pos _ _).le (sq_nonneg _)
  have hsum : ∑ j, ∑ k ∈ univ.erase j, secW β u j k * (u j + u k) ^ 2 = 0 := by linarith
  rw [sum_eq_zero_iff_of_nonneg (fun j _ => sum_nonneg fun k _ => hnn j k)] at hsum
  have hpair : ∀ j k, j ≠ k → u j + u k = 0 := fun j k hjk => by
    have h0 := (sum_eq_zero_iff_of_nonneg (fun k _ => hnn j k)).1 (hsum j (mem_univ j)) k
      (mem_erase.2 ⟨hjk.symm, mem_univ k⟩)
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 (sec_pos _ _).ne'
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  funext j
  have hcard : 1 < (univ.erase j).card := by
    rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]; omega
  obtain ⟨k, hk, l, hl, hkl⟩ := one_lt_card.1 hcard
  have e1 := hpair j k (ne_of_mem_erase hk).symm
  have e2 := hpair j l (ne_of_mem_erase hl).symm
  have e3 := hpair k l hkl
  have h0 : u j = 0 := by linarith
  have : β' j - β j = 0 := h0
  linarith

theorem sol_unique_main (hm : 3 ≤ m) (y : Fin m → ℕ) (β : Fin m → ℝ) (h : ∀ j, degMap β j = y j) :
    betaStar y = β := by
  have hex : ∃ β, ∀ j, delta (completeHost m) y β j = 0 := ⟨β, fun j => by rw [delta_complete', h, sub_self]⟩
  unfold betaStar
  rw [dif_pos hex]
  refine degMap_inj hm β _ fun j => ?_
  have hc := hex.choose_spec j
  rw [delta_complete'] at hc
  linarith [h j]

/-! ### The potential -/

/-- `L(u) = log(1 + eᵘ)`, with `L′ = λ`. -/
noncomputable def Lf (u : ℝ) : ℝ := Real.log (1 + Real.exp u)

/-- Tangent-line inequality for the convex `L`: `L(a) ≥ L(b) + λ(b)(a − b)`. -/
theorem Lf_tangent (a b : ℝ) : Lf b + logistic b * (a - b) ≤ Lf a := by
  have hp0 : 0 < logistic b := by unfold logistic; positivity
  have hp1 : logistic b < 1 := by
    unfold logistic; rw [div_lt_one (by positivity)]; linarith
  have hconv := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (a - b)) (sub_nonneg.2 hp1.le) hp0.le
    (by ring : (1 - logistic b) + logistic b = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have key : (1 - logistic b) + logistic b * Real.exp (a - b) = (1 + Real.exp a) / (1 + Real.exp b) := by
    unfold logistic
    rw [Real.exp_sub]
    have : (1 + Real.exp b) ≠ 0 := by positivity
    have : Real.exp b ≠ 0 := by positivity
    field_simp
    ring
  rw [key] at hconv
  have h2 := (Real.le_log_iff_exp_le (by positivity)).2 hconv
  rw [Real.log_div (by positivity) (by positivity)] at h2
  unfold Lf
  linarith

/-- `Φ(x) = Σ_{j≠k} L(x_j + x_k)` (ordered pairs), so `∇Φ = 2F`. -/
noncomputable def pot (x : Fin m → ℝ) : ℝ := ∑ j, ∑ k ∈ univ.erase j, Lf (x j + x k)

theorem pot_tangent (x y : Fin m → ℝ) : pot y + 2 * ∑ j, degMap y j * (x j - y j) ≤ pot x := by
  have h2 : 2 * ∑ j, degMap y j * (x j - y j) =
      ∑ j, ∑ k ∈ univ.erase j, logistic (y j + y k) * ((x j + x k) - (y j + y k)) := by
    have h := sum_symm (fun j k => logistic (y j + y k)) (fun j k => by rw [add_comm]) (x - y)
    simp only [Pi.sub_apply] at h
    rw [show ∑ j, ∑ k ∈ univ.erase j, logistic (y j + y k) * ((x j + x k) - (y j + y k)) =
        ∑ j, ∑ k ∈ univ.erase j, logistic (y j + y k) * ((x j - y j) + (x k - y k)) from
      sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring, h]
    unfold degMap
    congr 1
    exact sum_congr rfl fun j _ => mul_comm _ _
  unfold pot
  rw [h2, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_add_distrib]
  exact sum_le_sum fun k _ => Lf_tangent _ _

theorem continuous_Lf : Continuous Lf := by
  unfold Lf
  exact (continuous_const.add Real.continuous_exp).log fun x => (by positivity : (0 : ℝ) < 1 + Real.exp x).ne'

theorem continuous_pot : Continuous (pot (m := m)) :=
  continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
    continuous_Lf.comp ((continuous_apply j).add (continuous_apply k))

theorem continuous_degMap (j : Fin m) : Continuous fun x : Fin m → ℝ => degMap x j :=
  continuous_finsetSum _ fun k _ => continuous_logistic.comp ((continuous_apply j).add (continuous_apply k))

theorem abs_le_of_sumsq {u : Fin m → ℝ} {R : ℝ} (hR : 0 ≤ R) (hu : ∑ j, u j ^ 2 ≤ R ^ 2) (j : Fin m) :
    |u j| ≤ R := by
  have h1 : u j ^ 2 ≤ R ^ 2 := (single_le_sum (fun i _ => sq_nonneg (u i)) (mem_univ j)).trans hu
  nlinarith [sq_abs (u j), abs_nonneg (u j)]

/-! ### One step: solving `F(x₀ + u) = F(x₀) + Δ′` in a Euclidean ball -/

/-- If `F` is `c`-strongly monotone from `x₀` on the ball of radius `R` and `2‖Δ′‖₂ < cR`, then `F(x₀ + u) = F(x₀) + Δ′`
for some `u` in the ball: minimise `Φ(x₀ + u) − 2⟨F(x₀) + Δ′, u⟩` over the ball. -/
theorem local_step (x₀ Δ' : Fin m → ℝ) (R c : ℝ) (hR : 0 < R) (hc : 0 < c)
    (hmono : ∀ v : Fin m → ℝ, ∑ j, v j ^ 2 ≤ R ^ 2 →
      c * ∑ j, v j ^ 2 ≤ ∑ j, v j * (degMap (x₀ + v) j - degMap x₀ j))
    (hsmall : 4 * ∑ j, Δ' j ^ 2 < c ^ 2 * R ^ 2) :
    ∃ u : Fin m → ℝ, ∑ j, u j ^ 2 ≤ R ^ 2 ∧ ∀ j, degMap (x₀ + u) j = degMap x₀ j + Δ' j := by
  set t : Fin m → ℝ := fun j => degMap x₀ j + Δ' j with ht
  set K : Set (Fin m → ℝ) := {u | ∑ j, u j ^ 2 ≤ R ^ 2} with hK
  have hsq : Continuous fun u : Fin m → ℝ => ∑ j, u j ^ 2 :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_le hsq continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Fin m → ℝ)) (r := R)).subset fun u hu => ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
      intro j
      rw [Real.norm_eq_abs]
      exact abs_le_of_sumsq hR.le hu j
  set Ψ : (Fin m → ℝ) → ℝ := fun u => pot (x₀ + u) - 2 * ∑ j, t j * u j with hΨ
  have hΨc : Continuous Ψ :=
    (continuous_pot.comp (continuous_const.add continuous_id)).sub (by fun_prop)
  obtain ⟨u, hu, hmin⟩ := hKc.exists_isMinOn ⟨0, by simp [hK]; positivity⟩ hΨc.continuousOn
  -- Minty's inequality
  have minty : ∀ ζ ∈ K, 0 ≤ ∑ j, (degMap (x₀ + ζ) j - t j) * (ζ j - u j) := by
    intro ζ hζ
    have h1 : Ψ u ≤ Ψ ζ := hmin hζ
    have h2 := pot_tangent (x₀ + u) (x₀ + ζ)
    simp only [Pi.add_apply, add_sub_add_left_eq_sub] at h2
    have e : ∑ j, (degMap (x₀ + ζ) j - t j) * (ζ j - u j) =
        ∑ j, t j * u j - ∑ j, t j * ζ j - ∑ j, degMap (x₀ + ζ) j * (u j - ζ j) := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    simp only [hΨ] at h1
    rw [e]
    linarith
  -- the minimiser is interior
  have hint : ∑ j, u j ^ 2 < R ^ 2 := by
    set v : Fin m → ℝ := fun j => u j / 2 with hv
    have hvK : v ∈ K := by
      show ∑ j, (u j / 2) ^ 2 ≤ R ^ 2
      have : ∑ j, (u j / 2) ^ 2 = (∑ j, u j ^ 2) / 4 := by rw [sum_div]; exact sum_congr rfl fun j _ => by ring
      rw [this]
      have : ∑ j, u j ^ 2 ≤ R ^ 2 := hu
      have : 0 ≤ R ^ 2 := sq_nonneg R
      linarith
    have h1 := minty v hvK
    have h2 := hmono v hvK
    have e1 : ∑ j, (degMap (x₀ + v) j - t j) * (v j - u j) =
        ∑ j, Δ' j * v j - ∑ j, v j * (degMap (x₀ + v) j - degMap x₀ j) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [ht, hv]
      ring
    rw [e1] at h1
    have hCS := sum_mul_sq_le_sq_mul_sq univ Δ' v
    set V := ∑ j, v j ^ 2
    set P := ∑ j, Δ' j * v j
    set D := ∑ j, Δ' j ^ 2
    have hV0 : 0 ≤ V := sum_nonneg fun j _ => sq_nonneg _
    have hUV : ∑ j, u j ^ 2 = 4 * V := by
      simp only [V, hv, mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [hUV]
    by_contra hcon
    push_neg at hcon
    have hVpos : 0 < V := by nlinarith [sq_nonneg R, hR]
    have hcV : c * V ≤ P := by linarith
    have hP0 : 0 ≤ c * V := by positivity
    have h3 : (c * V) ^ 2 ≤ D * V := (pow_le_pow_left₀ hP0 hcV 2).trans hCS
    have h4 : c ^ 2 * V ≤ D := by
      have : c ^ 2 * V * V ≤ D * V := by nlinarith
      exact le_of_mul_le_mul_right this hVpos
    nlinarith
  -- stationarity
  set g : Fin m → ℝ := fun j => degMap (x₀ + u) j - t j with hg
  set h : ℝ → ℝ := fun ε => ∑ j, (degMap (x₀ + (u + ε • (-g))) j - t j) * (-g j) with hh
  have hcont : Continuous h := by
    refine continuous_finsetSum _ fun j _ => ?_
    refine ((continuous_degMap j).comp ?_).sub continuous_const |>.mul continuous_const
    exact continuous_const.add (continuous_const.add (continuous_id.smul continuous_const))
  have hK_ev : ∀ᶠ ε in nhds (0 : ℝ), ∑ j, (u + ε • (-g)) j ^ 2 < R ^ 2 := by
    have hc2 : Continuous fun ε : ℝ => ∑ j, (u + ε • (-g)) j ^ 2 :=
      hsq.comp (continuous_const.add (continuous_id.smul continuous_const))
    have h0 : (fun ε : ℝ => ∑ j, (u + ε • (-g)) j ^ 2) 0 < R ^ 2 := by simpa using hint
    exact hc2.continuousAt.eventually_lt continuousAt_const h0
  have hge : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ h ε := by
    filter_upwards [nhdsWithin_le_nhds hK_ev, self_mem_nhdsWithin] with ε hε hpos
    have h1 := minty (u + ε • (-g)) hε.le
    have e : ∑ j, (degMap (x₀ + (u + ε • (-g))) j - t j) * ((u + ε • (-g)) j - u j) = ε * h ε := by
      simp only [hh, mul_sum]
      exact sum_congr rfl fun j _ => by simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring
    rw [e] at h1
    exact nonneg_of_mul_nonneg_right (by linarith) (Set.mem_Ioi.1 hpos)
  have h0 : 0 ≤ h 0 := ge_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hge
  have h0' : h 0 = -∑ j, g j ^ 2 := by
    simp only [hh, zero_smul, add_zero, hg, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h0'] at h0
  have hg0 : ∑ j, g j ^ 2 = 0 := le_antisymm (by linarith) (sum_nonneg fun j _ => sq_nonneg _)
  rw [sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _] at hg0
  refine ⟨u, hu, fun j => ?_⟩
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hg0 j (mem_univ j))
  simp only [hg, ht] at this
  linarith

/-! ### The a priori bound (QINV) and MV -/

theorem apriori (hm : 6 ≤ m) (β Δ η : Fin m → ℝ) (θ a T wlo whi : ℝ) (hwlo : 0 < wlo)
    (hw : ∀ j k, j ≠ k → ∀ x, |x - (β j + β k)| ≤ 2 * T → wlo ≤ logisticDeriv x ∧ logisticDeriv x ≤ whi)
    (hηT : ∀ j, |η j| ≤ T) (hθ : 0 ≤ θ) (hF : ∀ j, degMap (β + η) j = degMap β j + θ * Δ j)
    (hΔ : ∀ j, |Δ j| ≤ a) :
    (∀ j, |η j| ≤ θ * (a * xi (wlo / whi) / (((m : ℝ) - 1) * wlo))) ∧
      ∑ j, |η j| ≤ θ * ((∑ j, |Δ j|) * xi (wlo / whi) / (((m : ℝ) - 1) * wlo)) := by
  set w := secW β η with hwdef
  have hwb : ∀ j k, j ≠ k → wlo ≤ w j k ∧ w j k ≤ whi := by
    intro j k hjk
    obtain ⟨τ, hτ, he⟩ := sec_eq (β j + β k) (η j + η k)
    show wlo ≤ sec _ _ ∧ sec _ _ ≤ whi
    rw [he]
    apply hw j k hjk
    rw [show β j + β k + τ * (η j + η k) - (β j + β k) = τ * (η j + η k) by ring, abs_mul, abs_of_nonneg hτ.1]
    calc τ * |η j + η k| ≤ 1 * (T + T) :=
          mul_le_mul hτ.2 ((abs_add_le _ _).trans (add_le_add (hηT j) (hηT k))) (abs_nonneg _) zero_le_one
      _ = 2 * T := by ring
  obtain ⟨hdet, hrow⟩ := QinvAux.qinv_main hm w wlo whi hwlo (secW_symm β η) hwb
  set Ξ := xi (wlo / whi) / (((m : ℝ) - 1) * wlo) with hΞ
  have hQη : (slap w).mulVec η = θ • Δ := by
    funext j
    rw [← degMap_sub, hF j]
    simp
  have hη : η = (slap w)⁻¹.mulVec (θ • Δ) := by
    rw [← hQη, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hsymmQ : Matrix.transpose (slap w) = slap w := by
    ext j k
    simp only [Matrix.transpose_apply, slap]
    by_cases hjk : j = k
    · subst hjk; rfl
    · rw [if_neg hjk, if_neg (Ne.symm hjk)]; exact secW_symm β η k j
  have hinvsymm : ∀ j k, (slap w)⁻¹ j k = (slap w)⁻¹ k j := by
    intro j k
    have := congrFun (congrFun (Matrix.transpose_nonsing_inv (slap w)) k) j
    rw [hsymmQ] at this
    simpa [Matrix.transpose_apply] using this
  have hcomp : ∀ j, |η j| ≤ ∑ k, |(slap w)⁻¹ j k| * (θ * |Δ k|) := by
    intro j
    conv_lhs => rw [hη]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    refine sum_congr rfl fun k _ => ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hθ]
  constructor
  · intro j
    refine (hcomp j).trans ?_
    calc ∑ k, |(slap w)⁻¹ j k| * (θ * |Δ k|) ≤ ∑ k, |(slap w)⁻¹ j k| * (θ * a) :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΔ k) hθ) (abs_nonneg _)
      _ = θ * a * ∑ k, |(slap w)⁻¹ j k| := by rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
      _ ≤ θ * a * Ξ := by
          have ha : 0 ≤ a := (abs_nonneg _).trans (hΔ j)
          exact mul_le_mul_of_nonneg_left (hrow j) (mul_nonneg hθ ha)
      _ = θ * (a * xi (wlo / whi) / (((m : ℝ) - 1) * wlo)) := by rw [hΞ, mul_div_assoc]; ring
  · calc ∑ j, |η j| ≤ ∑ j, ∑ k, |(slap w)⁻¹ j k| * (θ * |Δ k|) := sum_le_sum fun j _ => hcomp j
      _ = ∑ k, θ * |Δ k| * ∑ j, |(slap w)⁻¹ k j| := by
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by rw [hinvsymm]; ring
      _ ≤ ∑ k, θ * |Δ k| * Ξ :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrow k) (mul_nonneg hθ (abs_nonneg _))
      _ = θ * ((∑ j, |Δ j|) * xi (wlo / whi) / (((m : ℝ) - 1) * wlo)) := by
          rw [← sum_mul, ← mul_sum, hΞ, mul_div_assoc]; ring

/-- **MV (II.3).** -/
theorem mv_main (hm : 6 ≤ m) (β Δ : Fin m → ℝ) (a T wlo whi : ℝ) (hT : 0 < T) (hwlo : 0 < wlo)
    (hw : ∀ j k, j ≠ k → ∀ x, |x - (β j + β k)| ≤ 2 * T → wlo ≤ logisticDeriv x ∧ logisticDeriv x ≤ whi)
    (hΔ : ∀ j, |Δ j| ≤ a) (hρ : a * xi (wlo / whi) / (((m : ℝ) - 1) * wlo) < T) :
    ∃ η : Fin m → ℝ, (∀ j, degMap (β + η) j = degMap β j + Δ j) ∧
      (∀ j, |η j| ≤ a * xi (wlo / whi) / (((m : ℝ) - 1) * wlo)) ∧
      ∑ j, |η j| ≤ (∑ j, |Δ j|) * xi (wlo / whi) / (((m : ℝ) - 1) * wlo) := by
  set ρ := a * xi (wlo / whi) / (((m : ℝ) - 1) * wlo) with hρdef
  have ha : 0 ≤ a := (abs_nonneg _).trans (hΔ ⟨0, by omega⟩)
  have hm6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
  have hwhi : wlo ≤ whi := by
    have h := hw ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) (β ⟨0, by omega⟩ + β ⟨1, by omega⟩)
      (by simp; positivity)
    exact h.1.trans h.2
  have hα : 0 < wlo / whi := div_pos hwlo (hwlo.trans_le hwhi)
  have hxi : 0 < xi (wlo / whi) := by unfold xi; positivity
  have hm1 : 0 < (m : ℝ) - 1 := by linarith
  have hρ0 : 0 ≤ ρ := by positivity
  set R := T - ρ with hR
  have hR0 : 0 < R := by linarith
  set c := wlo * ((m : ℝ) - 2) with hc
  have hc0 : 0 < c := mul_pos hwlo (by linarith)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 2 * (a + 1) * m < N * (c * R) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (a + 1) * m / (c * R))
    exact ⟨N, by rwa [div_lt_iff₀ (by positivity)] at hN⟩
  have hN0 : (0 : ℝ) < N := by
    by_contra h0
    push_neg at h0
    have : (N : ℝ) * (c * R) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)
    have : 0 < 2 * (a + 1) * (m : ℝ) := by positivity
    linarith
  have step : ∀ i : ℕ, i ≤ N → ∃ η : Fin m → ℝ,
      (∀ j, degMap (β + η) j = degMap β j + ((i : ℝ) / N) * Δ j) ∧ ∀ j, |η j| ≤ ρ := by
    intro i
    induction i with
    | zero => intro _; exact ⟨0, fun j => by simp, fun j => by simp [hρ0]⟩
    | succ i ih =>
      intro hi
      obtain ⟨η, hF, hη⟩ := ih (by omega)
      have hmono : ∀ v : Fin m → ℝ, ∑ j, v j ^ 2 ≤ R ^ 2 →
          c * ∑ j, v j ^ 2 ≤ ∑ j, v j * (degMap (β + η + v) j - degMap (β + η) j) := by
        intro v hv
        simp only [degMap_sub]
        refine quad_lower _ (secW_symm _ _) wlo hwlo.le (fun j k hjk => ?_) v
        obtain ⟨τ, hτ, he⟩ := sec_eq ((β + η) j + (β + η) k) (v j + v k)
        show wlo ≤ sec _ _
        rw [he]
        refine (hw j k hjk _ ?_).1
        simp only [Pi.add_apply]
        rw [show β j + η j + (β k + η k) + τ * (v j + v k) - (β j + β k) = (η j + η k) + τ * (v j + v k) by ring]
        have hv1 := abs_le_of_sumsq hR0.le hv j
        have hv2 := abs_le_of_sumsq hR0.le hv k
        calc |η j + η k + τ * (v j + v k)| ≤ |η j| + |η k| + 1 * (|v j| + |v k|) := by
              refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) ?_)
              rw [abs_mul, abs_of_nonneg hτ.1]
              exact mul_le_mul hτ.2 (abs_add_le _ _) (abs_nonneg _) zero_le_one
          _ ≤ ρ + ρ + 1 * (R + R) := by gcongr <;> first | exact hη j | exact hη k
          _ = 2 * T := by rw [hR]; ring
      have hsmall : 4 * ∑ j, (Δ j / N) ^ 2 < c ^ 2 * R ^ 2 := by
        have h1 : ∑ j, (Δ j / N) ^ 2 ≤ ∑ _j : Fin m, a ^ 2 / (N : ℝ) ^ 2 := by
          refine sum_le_sum fun j _ => ?_
          rw [div_pow]
          exact div_le_div_of_nonneg_right ((sq_abs (Δ j)).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) (hΔ j) 2))
            (by positivity)
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        have h2 : 4 * ((m : ℝ) * (a ^ 2 / (N : ℝ) ^ 2)) < c ^ 2 * R ^ 2 := by
          have e : 4 * ((m : ℝ) * (a ^ 2 / (N : ℝ) ^ 2)) = 4 * (m : ℝ) * a ^ 2 / (N : ℝ) ^ 2 := by ring
          rw [e, div_lt_iff₀ (by positivity)]
          have h3 : (2 * (a + 1) * m) ^ 2 < (N * (c * R)) ^ 2 := pow_lt_pow_left₀ hN (by positivity) (by norm_num)
          have h4 : 4 * (m : ℝ) * a ^ 2 ≤ (2 * (a + 1) * m) ^ 2 := by
            have hm1' : (1 : ℝ) ≤ m := by linarith
            have h5 : (m : ℝ) * a ^ 2 ≤ (m : ℝ) ^ 2 * (a + 1) ^ 2 := by
              have h6 : a ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
              have h7 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
              calc (m : ℝ) * a ^ 2 ≤ (m : ℝ) * (a + 1) ^ 2 := mul_le_mul_of_nonneg_left h6 (by linarith)
                _ ≤ (m : ℝ) ^ 2 * (a + 1) ^ 2 := mul_le_mul_of_nonneg_right h7 (sq_nonneg _)
            nlinarith
          have h8 : (N * (c * R)) ^ 2 = c ^ 2 * R ^ 2 * N ^ 2 := by ring
          linarith
        linarith
      obtain ⟨u, hu, hFu⟩ := local_step (β + η) (fun j => Δ j / N) R c hR0 hc0 hmono hsmall
      have hF' : ∀ j, degMap (β + (η + u)) j = degMap β j + (((i + 1 : ℕ) : ℝ) / N) * Δ j := by
        intro j
        rw [← add_assoc, hFu j, hF j]
        push_cast
        field_simp
        ring
      have hT' : ∀ j, |(η + u) j| ≤ T := fun j => by
        have := abs_le_of_sumsq hR0.le hu j
        calc |η j + u j| ≤ |η j| + |u j| := abs_add_le _ _
          _ ≤ ρ + R := add_le_add (hη j) this
          _ = T := by rw [hR]; ring
      have hθ1 : ((i + 1 : ℕ) : ℝ) / N ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hi) hN0.le
      obtain ⟨h1, -⟩ := apriori hm β Δ (η + u) _ a T wlo whi hwlo hw hT' (by positivity) hF' hΔ
      exact ⟨η + u, hF', fun j => (h1 j).trans (mul_le_of_le_one_left hρ0 hθ1)⟩
  obtain ⟨η, hF, hη⟩ := step N le_rfl
  have hF1 : ∀ j, degMap (β + η) j = degMap β j + 1 * Δ j := by
    intro j; rw [hF j, div_self hN0.ne']
  obtain ⟨h1, h2⟩ := apriori hm β Δ η 1 a T wlo whi hwlo hw (fun j => (hη j).trans (by linarith)) zero_le_one hF1 hΔ
  exact ⟨η, fun j => by rw [hF1 j, one_mul], fun j => by simpa using h1 j, by simpa using h2⟩

end MVAux

end RegularSampling.IM
