/-
  ORDER (full_proof.md IV.6), probabilistic part: typicality at `R_s` (HYP (a)), single extreme vertices at large
  suffixes (HYP (b)), and KFOLD-λ for the `⌊η₁ D⌋` extreme vertices from `order_det`.
-/
import RegularSampling.Full.Order
import RegularSampling.Full.Hyp

namespace RegularSampling

namespace Rare

open Finset RegNode FullParams

variable {n : ℕ}

/-! ### Typicality and single extreme vertices -/

/-- At `s = n` every vertex has `y_j(n) = d = D_n`, so `Typ_n` always holds. -/
theorem typ_full {d : ℕ} (h2 : 2 * d ≤ n - 1) {η₁ : ℝ} (hη : 0 ≤ η₁) {G : Fin n → Fin n → Bool}
    (hG : G ∈ regAdj n d) : Typ d η₁ n G := by
  classical
  have hG' : IsRegAdj n d G := by simpa [regAdj] using hG
  obtain ⟨-, hdg, hdeg⟩ := hG'
  intro j _
  have hy : yk G j n = d := by
    unfold yk
    rw [← hdeg j]
    congr 1; ext i
    simp only [suffix, mem_filter, mem_univ, true_and, Nat.sub_self, zero_le]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨fun e => by rw [e, hdg] at h; exact Bool.false_ne_true h, h⟩
  have hD : Dk n d n = d := by
    rw [Dk_eq_lam, lamR_eq]
    rcases Nat.eq_zero_or_pos (n - 1) with h | h
    · have : d = 0 := by omega
      subst this; simp
    · field_simp
  rw [hy, hD, sub_self, abs_zero]
  exact mul_nonneg hη (by positivity)

theorem hRate_pos {θ : ℝ} (hθ : 0 < θ) (h1 : θ ≠ 1) : 0 < hRate θ := by
  unfold hRate
  have h := Real.log_lt_sub_one_of_pos (inv_pos.2 hθ) (by
    intro h; apply h1; rw [inv_eq_one] at h; exact h)
  rw [Real.log_inv] at h
  have h' : θ * (-Real.log θ) < θ * (θ⁻¹ - 1) := mul_lt_mul_of_pos_left h hθ
  rw [mul_sub, mul_inv_cancel₀ hθ.ne'] at h'
  linarith

/-- **One extreme vertex (HYP (b)).** `P(j is (θ_lo, θ_hi)-extreme at k) ≤ 3e^{−h D_k}` with
`h = min(h(θ_lo), h(θ_hi))`. -/
theorem extreme_bound {d k : ℕ} (h2 : 2 * d ≤ n - 1) (hk : k ≤ n) {j : Fin n} (hj : j ∈ suffix n k)
    {θlo θhi : ℝ} (hlo0 : 0 < θlo) (hlo : θlo < 1) (hhi : 1 < θhi) :
    (cnt n d (fun A => Extreme d θlo θhi A j k) : ℝ) ≤
      3 * Real.exp (-(Dk n d k * min (hRate θlo) (hRate θhi))) * (regAdj n d).card := by
  classical
  obtain ⟨r1, r2, r3⟩ := hyp_rate_main n d k hk j hj h2
  have b1 := r1 θlo hlo0 hlo
  have b2 := r2 θhi hhi
  have b3 := r3 θlo hlo0 hlo
  have hD := Dk_nonneg n d k
  have hN : (0 : ℝ) ≤ (regAdj n d).card := by positivity
  have hmin1 : Real.exp (-(Dk n d k * hRate θlo)) ≤ Real.exp (-(Dk n d k * min (hRate θlo) (hRate θhi))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left _ _) hD))
  have hmin2 : Real.exp (-(Dk n d k * hRate θhi)) ≤ Real.exp (-(Dk n d k * min (hRate θlo) (hRate θhi))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_right _ _) hD))
  have hsub : (cnt n d (fun A => Extreme d θlo θhi A j k) : ℝ) ≤
      (cnt n d (fun A => rk d A j k ≤ θlo) : ℝ) + (cnt n d (fun A => θhi ≤ rk d A j k) : ℝ) +
        (cnt n d (fun A => rbk d A j k ≤ θlo) : ℝ) := by
    rw [cnt_eq_sum, cnt_eq_sum, cnt_eq_sum, cnt_eq_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun A _ => ?_
    unfold Extreme
    by_cases h : rk d A j k < θlo ∨ θhi < rk d A j k ∨ rbk d A j k < θlo
    · rw [if_pos h]
      rcases h with h | h | h
      · rw [if_pos h.le]; split_ifs <;> norm_num
      · rw [if_pos h.le]; split_ifs <;> norm_num
      · rw [if_pos h.le]; split_ifs <;> norm_num
    · rw [if_neg h]; split_ifs <;> norm_num
  nlinarith [mul_le_mul_of_nonneg_right hmin1 hN, mul_le_mul_of_nonneg_right hmin2 hN]

/-- **Typicality (HYP (a)).** `P(¬Typ_s) ≤ 2s e^{−η₁² D_s/3}`. -/
theorem typ_bound {d s : ℕ} (h2 : 2 * d ≤ n - 1) (hs : s ≤ n) {η₁ : ℝ} (hη0 : 0 < η₁) (hη1 : η₁ ≤ 1) :
    (cnt n d (fun A => ¬ Typ d η₁ s A) : ℝ) ≤
      s * (2 * Real.exp (-(η₁ ^ 2 * Dk n d s / 3))) * (regAdj n d).card := by
  classical
  have hb : ∀ j ∈ suffix n s, (cnt n d (fun A => η₁ * Dk n d s ≤ |(yk A j s : ℝ) - Dk n d s|) : ℝ) ≤
      2 * Real.exp (-(η₁ ^ 2 * Dk n d s / 3)) * (regAdj n d).card :=
    fun j hj => hyp_dev_main n d s hs j hj h2 η₁ hη0 hη1
  have hsub : (cnt n d (fun A => ¬ Typ d η₁ s A) : ℝ) ≤
      ∑ j ∈ suffix n s, (cnt n d (fun A => η₁ * Dk n d s ≤ |(yk A j s : ℝ) - Dk n d s|) : ℝ) := by
    rw [cnt_eq_sum]
    simp_rw [cnt_eq_sum]
    rw [sum_comm]
    refine sum_le_sum fun A _ => ?_
    by_cases hT : Typ d η₁ s A
    · rw [if_neg (not_not.2 hT)]; exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
    · rw [if_pos hT]
      unfold Typ at hT; push Not at hT
      obtain ⟨j, hj, hjb⟩ := hT
      refine le_trans ?_ (single_le_sum (fun _ _ => by split_ifs <;> norm_num) hj)
      rw [if_pos hjb.le]
  refine hsub.trans ((sum_le_sum hb).trans (le_of_eq ?_))
  rw [sum_const, card_suffix hs, nsmul_eq_mul]; ring

/-! ### The union bound of ORDER -/

/-- Extend a stage assignment on `J` by `0`. -/
def kxExt (J : Finset (Fin n)) (f : ∀ a ∈ J, ℕ) : Fin n → ℕ := fun x => if h : x ∈ J then f x h else 0

/-- Stage assignments on `J` with values in `[lo, s]` and `x ∈ R_{f x}`. -/
def stageSet (J : Finset (Fin n)) (lo s : ℕ) : Finset (∀ a ∈ J, ℕ) :=
  (J.pi fun _ => Icc lo s).filter fun f => ∀ x (hx : x ∈ J), x ∈ suffix n (f x hx)

theorem card_stageSet_le (J : Finset (Fin n)) {lo : ℕ} (hlo : 1 ≤ lo) (s : ℕ) :
    (stageSet J lo s).card ≤ s ^ J.card := by
  calc (stageSet J lo s).card ≤ (J.pi fun _ => Icc lo s).card := card_filter_le _ _
    _ = ∏ _a ∈ J, (Icc lo s).card := card_pi _ _
    _ ≤ ∏ _a ∈ J, s := Finset.prod_le_prod fun _ _ => by rw [Nat.card_Icc]; omega
    _ = s ^ J.card := prod_const _

open Classical in
/-- The per-stage terms of the union bound. -/
noncomputable def orderTerm (d : ℕ) (η₁ θlo θhi : ℝ) (s k mh : ℕ) (G : Fin n → Fin n → Bool) : ℝ :=
  (if ¬ Typ d η₁ s G then 1 else 0) +
    ∑ x : Fin n, ∑ k' ∈ Ioc s n, (if x ∈ suffix n k' ∧ Extreme d θlo θhi G x k' then 1 else 0) +
    ∑ J ∈ (suffix n s).powersetCard k, ∑ f ∈ stageSet J (mh + 1) s,
      (if Typ d η₁ s G ∧ ∀ j ∈ J, Extreme d θlo θhi G j (kxExt J f j) then 1 else 0)

theorem orderTerm_nonneg (d : ℕ) (η₁ θlo θhi : ℝ) (s k mh : ℕ) (G : Fin n → Fin n → Bool) :
    0 ≤ orderTerm d η₁ θlo θhi s k mh G := by
  unfold orderTerm
  refine add_nonneg (add_nonneg (by split_ifs <;> norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_) <;> split_ifs <;> norm_num

open Classical in
/-- **The union bound, pointwise.** A failure of the cap is caught at the first failing stage `m̂`: by `¬Typ_s`, by a
single vertex extreme at a suffix larger than `s`, or by `⌊η₁ D_m̂⌋` vertices of `R_s` extreme at stages in
`(m̂, s]`. -/
theorem order_pointwise (Θ : FullParams) (d : ℕ) (hε : 0 < Θ.ε) (hK : 2 ≤ Θ.K) {η₁ : ℝ} (hη0 : 0 ≤ η₁)
    (hη1 : η₁ ≤ (Θ.ε : ℝ) / 16) (hηK : η₁ * Θ.K ≤ 1 / 16) (h2 : 2 * d ≤ n - 1) (hl0 : 0 < lamR n d) {m : ℕ}
    (hm2 : 2 ≤ m) (sf : ℕ → ℕ) (G : Fin n → Fin n → Bool) :
    (if ¬ OrderGood Θ n d η₁ m G then (1 : ℝ) else 0) ≤
      ∑ mh ∈ Icc m n, orderTerm d η₁ (17 * (Θ.ε : ℝ) / 16) ((Θ.K : ℝ) - 1 / 16) (sf mh)
        ⌊η₁ * Dk n d mh⌋₊ mh G := by
  have hnn := fun mh => orderTerm_nonneg (n := n) d η₁ (17 * (Θ.ε : ℝ) / 16) ((Θ.K : ℝ) - 1 / 16) (sf mh)
    ⌊η₁ * Dk n d mh⌋₊ mh G
  by_cases hfail : ¬ OrderGood Θ n d η₁ m G
  · rw [if_pos hfail]
    obtain ⟨mh, hmh, hmhn, J, hJc, hJ⟩ := order_det Θ d hε hK hη0 hη1 hηK h2 hl0 hm2 hfail
    choose kx hkx using hJ
    refine le_trans ?_ (single_le_sum (fun mh _ => hnn mh) (mem_Icc.2 ⟨hmh, hmhn.le⟩))
    unfold orderTerm
    set s := sf mh
    by_cases hT : Typ d η₁ s G
    · by_cases hhi : ∃ x, ∃ hx : x ∈ J, s < kx x hx
      · obtain ⟨x, hx, hxs⟩ := hhi
        obtain ⟨h1, h2', h3, h4⟩ := hkx x hx
        have hsum : (1 : ℝ) ≤ ∑ x : Fin n, ∑ k' ∈ Ioc s n,
            (if x ∈ suffix n k' ∧ Extreme d (17 * (Θ.ε : ℝ) / 16) ((Θ.K : ℝ) - 1 / 16) G x k' then 1 else 0) := by
          refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num)
            (mem_univ x))
          refine le_trans ?_ (single_le_sum (fun _ _ => by split_ifs <;> norm_num) (mem_Ioc.2 ⟨hxs, h2'⟩))
          rw [if_pos ⟨h3, h4⟩]
        have h3n : (0 : ℝ) ≤ ∑ J ∈ (suffix n s).powersetCard ⌊η₁ * Dk n d mh⌋₊, ∑ f ∈ stageSet J (mh + 1) s,
            (if Typ d η₁ s G ∧ ∀ j ∈ J, Extreme d (17 * (Θ.ε : ℝ) / 16) ((Θ.K : ℝ) - 1 / 16) G j (kxExt J f j)
              then 1 else 0) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
        have h1n : (0 : ℝ) ≤ if ¬ Typ d η₁ s G then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · push Not at hhi
        have hJs : J ∈ (suffix n s).powersetCard ⌊η₁ * Dk n d mh⌋₊ := by
          refine mem_powersetCard.2 ⟨fun x hx => ?_, hJc⟩
          obtain ⟨-, -, h3, -⟩ := hkx x hx
          exact suffix_mono (hhi x hx) h3
        have hf : kx ∈ stageSet J (mh + 1) s := by
          refine mem_filter.2 ⟨mem_pi.2 fun x hx => ?_, fun x hx => (hkx x hx).2.2.1⟩
          obtain ⟨h1, -, -, -⟩ := hkx x hx
          exact mem_Icc.2 ⟨h1, hhi x hx⟩
        have hsum : (1 : ℝ) ≤ ∑ J ∈ (suffix n s).powersetCard ⌊η₁ * Dk n d mh⌋₊, ∑ f ∈ stageSet J (mh + 1) s,
            (if Typ d η₁ s G ∧ ∀ j ∈ J, Extreme d (17 * (Θ.ε : ℝ) / 16) ((Θ.K : ℝ) - 1 / 16) G j (kxExt J f j)
              then 1 else 0) := by
          refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) hJs)
          refine le_trans ?_ (single_le_sum (fun _ _ => by split_ifs <;> norm_num) hf)
          rw [if_pos ⟨hT, fun j hj => by simp only [kxExt, hj, ↓reduceDIte]; exact (hkx j hj).2.2.2⟩]
        have h1n : (0 : ℝ) ≤ if ¬ Typ d η₁ s G then 1 else 0 := by split_ifs <;> norm_num
        have h2n : (0 : ℝ) ≤ ∑ x : Fin n, ∑ k' ∈ Ioc s n,
            (if x ∈ suffix n k' ∧ Extreme d (17 * (Θ.ε : ℝ) / 16) ((Θ.K : ℝ) - 1 / 16) G x k' then 1 else 0) :=
          sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
        linarith
    · rw [if_pos hT]
      have h2n : (0 : ℝ) ≤ ∑ x : Fin n, ∑ k' ∈ Ioc s n,
          (if x ∈ suffix n k' ∧ Extreme d (17 * (Θ.ε : ℝ) / 16) ((Θ.K : ℝ) - 1 / 16) G x k' then 1 else 0) :=
        sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have h3n : (0 : ℝ) ≤ ∑ J ∈ (suffix n s).powersetCard ⌊η₁ * Dk n d mh⌋₊, ∑ f ∈ stageSet J (mh + 1) s,
          (if Typ d η₁ s G ∧ ∀ j ∈ J, Extreme d (17 * (Θ.ε : ℝ) / 16) ((Θ.K : ℝ) - 1 / 16) G j (kxExt J f j)
            then 1 else 0) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num
      linarith
  · rw [if_neg hfail]; exact sum_nonneg fun mh _ => hnn mh

/-! ### Numerics -/

theorem Dk_mono {d m mh : ℕ} (h : m ≤ mh) : Dk n d m ≤ Dk n d mh := by
  unfold Dk; exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le_sub_right h 1) (lamR_nonneg n d)

/-- `6B m^{1/8} ≤ D_m` propagates to larger stages. -/
theorem eighth_le_D {B : ℝ} {d m mh : ℕ} (hB : 0 ≤ B) (hm : 2 ≤ m) (hmh : m ≤ mh)
    (h : 6 * B * (m : ℝ) ^ ((1 : ℝ) / 8) ≤ Dk n d m) : 6 * B * (mh : ℝ) ^ ((1 : ℝ) / 8) ≤ Dk n d mh := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmm : (m : ℝ) ≤ mh := by exact_mod_cast hmh
  have hr1 : (1 : ℝ) ≤ (mh : ℝ) / m := by rw [le_div_iff₀ hm0]; linarith
  have hsplit : (mh : ℝ) ^ ((1 : ℝ) / 8) = (m : ℝ) ^ ((1 : ℝ) / 8) * ((mh : ℝ) / m) ^ ((1 : ℝ) / 8) := by
    rw [← Real.mul_rpow hm0.le (by positivity), mul_div_cancel₀ _ hm0.ne']
  have hrle : ((mh : ℝ) / m) ^ ((1 : ℝ) / 8) ≤ (mh : ℝ) / m := by
    calc ((mh : ℝ) / m) ^ ((1 : ℝ) / 8) ≤ ((mh : ℝ) / m) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
      _ = (mh : ℝ) / m := Real.rpow_one _
  have hDm : Dk n d m = lamR n d * ((m : ℝ) - 1) := by rw [Dk_eq_lam, Nat.cast_sub (by omega)]; simp
  have hDmh : Dk n d mh = lamR n d * ((mh : ℝ) - 1) := by rw [Dk_eq_lam, Nat.cast_sub (by omega)]; simp
  have hl := lamR_nonneg n d
  have h8 : 0 ≤ 6 * B * (m : ℝ) ^ ((1 : ℝ) / 8) := by positivity
  calc 6 * B * (mh : ℝ) ^ ((1 : ℝ) / 8) = 6 * B * (m : ℝ) ^ ((1 : ℝ) / 8) * ((mh : ℝ) / m) ^ ((1 : ℝ) / 8) := by
        rw [hsplit]; ring
    _ ≤ Dk n d m * ((mh : ℝ) / m) :=
        mul_le_mul h hrle (by positivity) (le_trans h8 h)
    _ = lamR n d * (((m : ℝ) - 1) * mh / m) := by rw [hDm]; ring
    _ ≤ lamR n d * ((mh : ℝ) - 1) := by
        apply mul_le_mul_of_nonneg_left _ hl
        rw [div_le_iff₀ hm0]; nlinarith
    _ = Dk n d mh := hDmh.symm

/-- `n ≤ e^{m/3}` when `m ≥ 3(⌊log₂ n⌋ + 1)`. -/
theorem n_le_exp {m : ℕ} (hm : 3 * (Nat.log 2 n + 1) ≤ m) : (n : ℝ) ≤ Real.exp ((m : ℝ) / 3) := by
  have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
  have h1' : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n).succ := by exact_mod_cast h1.le
  have h2 : (2 : ℝ) ^ (Nat.log 2 n).succ ≤ Real.exp ((Nat.log 2 n).succ : ℝ) := by
    rw [← Real.exp_one_rpow, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  have h3 : ((Nat.log 2 n).succ : ℝ) ≤ (m : ℝ) / 3 := by
    rw [le_div_iff₀ (by norm_num)]
    have : 3 * ((Nat.log 2 n).succ) ≤ m := hm
    exact_mod_cast (by omega : (Nat.log 2 n).succ * 3 ≤ m)
  exact h1'.trans (h2.trans (Real.exp_le_exp.2 h3))

/-- A power is eventually below `e^{β x^{1/8}}`, explicitly: `c x^6 ≤ e^{β x^{1/8}}` once `x^{1/8} ≥ c·49!/β⁴⁹`. -/
theorem poly_le_exp_eighth {c β x : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) (hx : 0 ≤ x)
    (hbig : c * (Nat.factorial 49) / β ^ 49 ≤ x ^ ((1 : ℝ) / 8)) : c * x ^ 6 ≤ Real.exp (β * x ^ ((1 : ℝ) / 8)) := by
  set y := x ^ ((1 : ℝ) / 8) with hy
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx _
  have hx6 : y ^ 48 = x ^ 6 := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx,
      show (1 : ℝ) / 8 * ((48 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have he := Real.pow_div_factorial_le_exp (x := β * y) (mul_nonneg hβ.le hy0) 49
  rw [← hx6]
  refine le_trans ?_ he
  rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos 49), mul_pow]
  rw [div_le_iff₀ (by positivity)] at hbig
  have : c * y ^ 48 * (Nat.factorial 49 : ℝ) = (c * (Nat.factorial 49 : ℝ)) * y ^ 48 := by ring
  rw [this]
  calc (c * (Nat.factorial 49 : ℝ)) * y ^ 48 ≤ (y * β ^ 49) * y ^ 48 :=
        mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = β ^ 49 * y ^ 49 := by ring

/-- `c x^6 ≤ e^{β x^{1/8}}` beyond an explicit threshold on `x^{1/8}`. -/
theorem poly_le_exp_eighth' {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 < β) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 ≤ x → A ≤ x ^ ((1 : ℝ) / 8) → c * x ^ 6 ≤ Real.exp (β * x ^ ((1 : ℝ) / 8)) :=
  ⟨c * (Nat.factorial 49) / β ^ 49, by positivity, fun _ hx hA => poly_le_exp_eighth hc hβ hx hA⟩

/-- Once `x ≥ A^8` (for `A ≥ 0`), `x^{1/8} ≥ A`. -/
theorem eighth_ge {A x : ℝ} (hA : 0 ≤ A) (hx : A ^ 8 ≤ x) : A ≤ x ^ ((1 : ℝ) / 8) := by
  have : (A ^ 8) ^ ((1 : ℝ) / 8) = A := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hA]; norm_num
  rw [← this]
  exact Real.rpow_le_rpow (by positivity) hx (by norm_num)

/-! ### The three parts of a stage term -/

theorem cnt_mono {d : ℕ} {E E' : (Fin n → Fin n → Bool) → Prop} (h : ∀ A, E A → E' A) :
    (cnt n d E : ℝ) ≤ cnt n d E' := by
  classical
  unfold cnt; exact_mod_cast card_le_card (monotone_filter_right _ fun A _ hA => h A hA)

open Classical in
theorem orderTerm_sum (d : ℕ) (η₁ θlo θhi : ℝ) (s k mh : ℕ) :
    ∑ G ∈ regAdj n d, orderTerm d η₁ θlo θhi s k mh G =
      (cnt n d (fun A => ¬ Typ d η₁ s A) : ℝ) +
        ∑ x : Fin n, ∑ k' ∈ Ioc s n, (cnt n d (fun A => x ∈ suffix n k' ∧ Extreme d θlo θhi A x k') : ℝ) +
        ∑ J ∈ (suffix n s).powersetCard k, ∑ f ∈ stageSet J (mh + 1) s,
          (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j (kxExt J f j)) : ℝ) := by
  unfold orderTerm
  rw [sum_add_distrib, sum_add_distrib, cnt_eq_sum]
  congr 1
  · congr 1
    rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun k' _ => (cnt_eq_sum _ _ _).symm
  · rw [sum_comm]; refine sum_congr rfl fun J _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun f _ => (cnt_eq_sum _ _ _).symm

/-- Part B: single vertices extreme at suffixes larger than `s`. -/
theorem partB {d s : ℕ} (h2 : 2 * d ≤ n - 1) {θlo θhi : ℝ} (hlo0 : 0 < θlo) (hlo : θlo < 1) (hhi : 1 < θhi) :
    ∑ x : Fin n, ∑ k' ∈ Ioc s n, (cnt n d (fun A => x ∈ suffix n k' ∧ Extreme d θlo θhi A x k') : ℝ) ≤
      n * ((n - s : ℕ) * (3 * Real.exp (-(Dk n d s * min (hRate θlo) (hRate θhi))))) * (regAdj n d).card := by
  have hh : 0 ≤ min (hRate θlo) (hRate θhi) :=
    le_min (Hypergeom.hRate_nonneg hlo0) (Hypergeom.hRate_nonneg (by linarith))
  have hN : (0 : ℝ) ≤ (regAdj n d).card := by positivity
  have hterm : ∀ x : Fin n, ∀ k' ∈ Ioc s n, (cnt n d (fun A => x ∈ suffix n k' ∧ Extreme d θlo θhi A x k') : ℝ) ≤
      3 * Real.exp (-(Dk n d s * min (hRate θlo) (hRate θhi))) * (regAdj n d).card := by
    intro x k' hk'
    obtain ⟨hsk, hkn⟩ := mem_Ioc.1 hk'
    by_cases hx : x ∈ suffix n k'
    · refine (cnt_mono fun A hA => hA.2).trans ((extreme_bound h2 hkn hx hlo0 hlo hhi).trans ?_)
      gcongr
      exact Dk_mono hsk.le
    · have : (cnt n d (fun A => x ∈ suffix n k' ∧ Extreme d θlo θhi A x k') : ℝ) = 0 := by
        classical
        unfold cnt; simp [hx]
      rw [this]; positivity
  calc _ ≤ ∑ _x : Fin n, ∑ _k' ∈ Ioc s n, 3 * Real.exp (-(Dk n d s * min (hRate θlo) (hRate θhi))) *
        (regAdj n d).card := sum_le_sum fun x _ => sum_le_sum fun k' hk' => hterm x k' hk'
    _ = _ := by
        rw [sum_const, sum_const, card_univ, Fintype.card_fin, Nat.card_Ioc, nsmul_eq_mul, nsmul_eq_mul]
        ring

/-- Part C: KFOLD for every set `J ⊆ R_s` of size `k` and every stage assignment. -/
theorem partC {d s mh k : ℕ} {η₁ θlo θhi h₁ Cs : ℝ} (hCs : 0 ≤ Cs)
    (hKF : ∀ J : Finset (Fin n), J ⊆ suffix n s → (J.card : ℝ) ≤ η₁ * Dk n d s → (J.card : ℝ) ≤ Dk n d mh / 64 →
      ∀ kj : Fin n → ℕ, (∀ j ∈ J, mh ≤ kj j ∧ kj j ≤ s ∧ j ∈ suffix n (kj j)) →
        (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j (kj j)) : ℝ) ≤
          (∏ j ∈ J, 3 * Cs * Real.exp (-(h₁ * Dk n d (kj j)))) * (regAdj n d).card)
    (hh₁ : 0 ≤ h₁) (hk1 : (k : ℝ) ≤ η₁ * Dk n d s) (hk2 : (k : ℝ) ≤ Dk n d mh / 64) :
    ∑ J ∈ (suffix n s).powersetCard k, ∑ f ∈ stageSet J (mh + 1) s,
        (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j (kxExt J f j)) : ℝ) ≤
      (s : ℝ) ^ k * (s : ℝ) ^ k * (3 * Cs * Real.exp (-(h₁ * Dk n d mh))) ^ k * (regAdj n d).card := by
  have hN : (0 : ℝ) ≤ (regAdj n d).card := by positivity
  have hb0 : 0 ≤ 3 * Cs * Real.exp (-(h₁ * Dk n d mh)) := by positivity
  have hterm : ∀ J ∈ (suffix n s).powersetCard k, ∀ f ∈ stageSet J (mh + 1) s,
      (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j (kxExt J f j)) : ℝ) ≤
        (3 * Cs * Real.exp (-(h₁ * Dk n d mh))) ^ k * (regAdj n d).card := by
    intro J hJ f hf
    obtain ⟨hJs, hJc⟩ := mem_powersetCard.1 hJ
    obtain ⟨hfpi, hfsuf⟩ := mem_filter.1 hf
    have hkj : ∀ j ∈ J, mh ≤ kxExt J f j ∧ kxExt J f j ≤ s ∧ j ∈ suffix n (kxExt J f j) := by
      intro j hj
      have := mem_Icc.1 (mem_pi.1 hfpi j hj)
      simp only [kxExt, hj, ↓reduceDIte]
      exact ⟨by omega, this.2, hfsuf j hj⟩
    refine (hKF J hJs (by rw [hJc]; exact hk1) (by rw [hJc]; exact hk2) (kxExt J f) hkj).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hN
    rw [← hJc, ← prod_const]
    refine prod_le_prod₀ (fun j _ => by positivity) fun j hj => ?_
    gcongr
    exact Dk_mono (hkj j hj).1
  calc _ ≤ ∑ J ∈ (suffix n s).powersetCard k, ∑ f ∈ stageSet J (mh + 1) s,
        (3 * Cs * Real.exp (-(h₁ * Dk n d mh))) ^ k * (regAdj n d).card :=
        sum_le_sum fun J hJ => sum_le_sum fun f hf => hterm J hJ f hf
    _ ≤ ∑ J ∈ (suffix n s).powersetCard k, (s : ℝ) ^ k *
        ((3 * Cs * Real.exp (-(h₁ * Dk n d mh))) ^ k * (regAdj n d).card) := by
        refine sum_le_sum fun J hJ => ?_
        rw [sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := card_stageSet_le J (le_add_self : 1 ≤ mh + 1) s
        rw [(mem_powersetCard.1 hJ).2] at this
        exact_mod_cast this
    _ = ((suffix n s).card.choose k : ℝ) * ((s : ℝ) ^ k *
        ((3 * Cs * Real.exp (-(h₁ * Dk n d mh))) ^ k * (regAdj n d).card)) := by
        rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ (s : ℝ) ^ k * ((s : ℝ) ^ k * ((3 * Cs * Real.exp (-(h₁ * Dk n d mh))) ^ k * (regAdj n d).card)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : (suffix n s).card ≤ s := by
          unfold suffix
          calc _ ≤ (univ.filter fun i : Fin n => n - s ≤ (i : ℕ)).card := le_rfl
            _ ≤ s := by
              have := card_le_card (show (univ.filter fun i : Fin n => n - s ≤ (i : ℕ)) ⊆
                  (univ.filter fun i : Fin n => n - min s n ≤ (i : ℕ)) from fun i hi => by
                    simp only [mem_filter, mem_univ, true_and] at hi ⊢; omega)
              rw [show (univ.filter fun i : Fin n => n - min s n ≤ (i : ℕ)) = suffix n (min s n) from rfl,
                card_suffix (min_le_right _ _)] at this
              omega
        have := Nat.choose_le_pow ((suffix n s).card) k
        calc (((suffix n s).card.choose k : ℕ) : ℝ) ≤ (((suffix n s).card ^ k : ℕ) : ℝ) := by exact_mod_cast this
          _ ≤ (s : ℝ) ^ k := by push_cast; exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1) k
    _ = _ := by ring

/-! ### One stage -/

/-- Shared facts at a stage `m̂` with `s = min(n, ⌈L m̂/λ⌉)`. -/
theorem stage_facts {d m mh s : ℕ} {L : ℝ} (h2 : 2 * d ≤ n - 1) (hl0 : 0 < lamR n d) (hL1 : 1 ≤ L)
    (hm2 : 2 ≤ m) (hmh : m ≤ mh) (hmhn : mh ≤ n) (hs : s = min n ⌈L * mh / lamR n d⌉₊) (hD1 : 1 ≤ Dk n d mh) :
    mh ≤ s ∧ s ≤ n ∧ (s : ℝ) ≤ 2 * L * (mh : ℝ) ^ 2 ∧ Dk n d s ≤ s ∧ (s < n → L * mh - 1 ≤ Dk n d s) := by
  have hl := lamR_le_half h2
  have hmh2 : (2 : ℝ) ≤ mh := by exact_mod_cast hm2.trans hmh
  have hDmh : Dk n d mh = lamR n d * ((mh : ℝ) - 1) := by rw [Dk_eq_lam, Nat.cast_sub (by omega)]; simp
  have hlinv : 1 / lamR n d ≤ mh := by
    rw [div_le_iff₀ hl0]; rw [hDmh] at hD1; nlinarith
  have hceil : L * mh / lamR n d ≤ ⌈L * mh / lamR n d⌉₊ := Nat.le_ceil _
  have hLm : (mh : ℝ) ≤ L * mh / lamR n d := by
    rw [le_div_iff₀ hl0]; nlinarith
  have hsn : s ≤ n := by rw [hs]; exact min_le_left _ _
  have hmhs : mh ≤ s := by
    rw [hs]; refine le_min hmhn ?_
    exact_mod_cast hLm.trans hceil
  have hsR : (s : ℝ) ≤ 2 * L * (mh : ℝ) ^ 2 := by
    have h1 : (s : ℝ) ≤ L * mh / lamR n d + 1 := by
      have : s ≤ ⌈L * mh / lamR n d⌉₊ := by rw [hs]; exact min_le_right _ _
      calc (s : ℝ) ≤ ⌈L * mh / lamR n d⌉₊ := by exact_mod_cast this
        _ ≤ L * mh / lamR n d + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h2' : L * mh / lamR n d ≤ L * mh * mh := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hlinv (by positivity)
    nlinarith
  have hmhs' : (mh : ℝ) ≤ s := by exact_mod_cast hmhs
  have hDs : Dk n d s = lamR n d * ((s : ℝ) - 1) := by rw [Dk_eq_lam, Nat.cast_sub (by omega)]; simp
  refine ⟨hmhs, hsn, hsR, by rw [hDs]; nlinarith, fun hsn' => ?_⟩
  have hs' : s = ⌈L * mh / lamR n d⌉₊ := by
    rw [hs] at hsn' ⊢
    rcases min_lt_iff.1 hsn' with h | h
    · exact absurd h (lt_irrefl _)
    · exact min_eq_right h.le
  have hsge : L * mh / lamR n d ≤ s := by rw [hs']; exact hceil
  rw [hDs]
  have : L * mh / lamR n d * lamR n d = L * mh := div_mul_cancel₀ _ hl0.ne'
  nlinarith

theorem four_le_exp_two : (4 : ℝ) ≤ Real.exp 2 := by
  have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2); linarith

/-- Part A at one stage: `P(¬Typ_s) ≤ e^{−am}/(2n)`. -/
theorem stage_A {d m mh s : ℕ} {η₁ L a : ℝ} (h2 : 2 * d ≤ n - 1) (hη0 : 0 < η₁) (hη1 : η₁ ≤ 1) (ha : 0 < a)
    (hL2 : a + 3 ≤ η₁ ^ 2 * L / 3) (hm2 : 2 ≤ m) (hmh : m ≤ mh) (hmhn : mh ≤ n)
    (hnexp : (n : ℝ) ≤ Real.exp ((m : ℝ) / 3)) (hsn : s ≤ n) (hlarge : s < n → L * mh - 1 ≤ Dk n d s) :
    (cnt n d (fun A => ¬ Typ d η₁ s A) : ℝ) ≤ Real.exp (-(a * m)) / (2 * n) * (regAdj n d).card := by
  have hN0 : (0 : ℝ) ≤ (regAdj n d).card := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hm2.trans hmh).trans hmhn
  have hn0 : (0 : ℝ) < n := by linarith
  have hmm : (m : ℝ) ≤ mh := by exact_mod_cast hmh
  have hnexp' : (n : ℝ) ≤ Real.exp ((mh : ℝ) / 3) := hnexp.trans (Real.exp_le_exp.2 (by linarith))
  rcases eq_or_lt_of_le hsn with heq | hlt
  · have hall : ∀ A ∈ regAdj n d, Typ d η₁ s A := fun A hA => heq ▸ typ_full h2 hη0.le hA
    have : (cnt n d (fun A => ¬ Typ d η₁ s A) : ℝ) = 0 := by
      classical
      rw [cnt_eq_sum]
      exact sum_eq_zero fun A hA => by rw [if_neg (not_not.2 (hall A hA))]
    rw [this]; positivity
  · refine (typ_bound h2 hsn hη0 hη1).trans ?_
    apply mul_le_mul_of_nonneg_right _ hN0
    have hDl := hlarge hlt
    have hsn' : (s : ℝ) ≤ n := by exact_mod_cast hsn
    rw [le_div_iff₀ (by positivity)]
    have e1 : Real.exp (-(η₁ ^ 2 * Dk n d s / 3)) ≤ Real.exp (1 / 3 - (a + 3) * mh) := by
      apply Real.exp_le_exp.2
      have : η₁ ^ 2 * (L * mh - 1) ≤ η₁ ^ 2 * Dk n d s := mul_le_mul_of_nonneg_left hDl (by positivity)
      have : η₁ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have e2 : (n : ℝ) * n ≤ Real.exp (2 * ((mh : ℝ) / 3)) := by
      rw [two_mul, Real.exp_add]; exact mul_le_mul hnexp' hnexp' hn0.le (Real.exp_pos _).le
    have e3 : 4 * Real.exp (2 * ((mh : ℝ) / 3)) * Real.exp (1 / 3 - (a + 3) * mh) ≤ Real.exp (-(a * m)) := by
      rw [mul_assoc, ← Real.exp_add]
      calc 4 * Real.exp (2 * ((mh : ℝ) / 3) + (1 / 3 - (a + 3) * mh))
          ≤ Real.exp 2 * Real.exp (2 * ((mh : ℝ) / 3) + (1 / 3 - (a + 3) * mh)) :=
            mul_le_mul_of_nonneg_right four_le_exp_two (Real.exp_pos _).le
        _ = Real.exp (2 + (2 * ((mh : ℝ) / 3) + (1 / 3 - (a + 3) * mh))) := by rw [← Real.exp_add]
        _ ≤ Real.exp (-(a * m)) := by
          apply Real.exp_le_exp.2
          have hmh2 : (2 : ℝ) ≤ mh := by exact_mod_cast hm2.trans hmh
          have := mul_le_mul_of_nonneg_left hmm ha.le
          nlinarith
    have he := Real.exp_pos (-(η₁ ^ 2 * Dk n d s / 3))
    calc (s : ℝ) * (2 * Real.exp (-(η₁ ^ 2 * Dk n d s / 3))) * (2 * n)
        ≤ 4 * ((n : ℝ) * n) * Real.exp (1 / 3 - (a + 3) * mh) := by
          have := mul_le_mul hsn' e1 he.le hn0.le
          nlinarith
      _ ≤ 4 * Real.exp (2 * ((mh : ℝ) / 3)) * Real.exp (1 / 3 - (a + 3) * mh) := by gcongr
      _ ≤ Real.exp (-(a * m)) := e3

/-- Part B at one stage: single vertices extreme at suffixes larger than `s`, `≤ e^{−am}/(2n)`. -/
theorem stage_B {d m mh s : ℕ} {θlo θhi L a : ℝ} (h2 : 2 * d ≤ n - 1) (hlo0 : 0 < θlo) (hlo : θlo < 1)
    (hhi : 1 < θhi) (hh₂ : 0 < min (hRate θlo) (hRate θhi)) (hh₂1 : min (hRate θlo) (hRate θhi) ≤ 1)
    (ha : 0 < a) (hL3 : a + 3 ≤ min (hRate θlo) (hRate θhi) * L) (hm2 : 2 ≤ m) (hmh : m ≤ mh) (hmhn : mh ≤ n)
    (hnexp : (n : ℝ) ≤ Real.exp ((m : ℝ) / 3)) (hsn : s ≤ n) (hlarge : s < n → L * mh - 1 ≤ Dk n d s) :
    ∑ x : Fin n, ∑ k' ∈ Ioc s n, (cnt n d (fun A => x ∈ suffix n k' ∧ Extreme d θlo θhi A x k') : ℝ) ≤
      Real.exp (-(a * m)) / (2 * n) * (regAdj n d).card := by
  have hN0 : (0 : ℝ) ≤ (regAdj n d).card := by positivity
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (hm2.trans hmh).trans hmhn
  have hn0 : (0 : ℝ) < n := by linarith
  have hmm : (m : ℝ) ≤ mh := by exact_mod_cast hmh
  have hnexp' : (n : ℝ) ≤ Real.exp ((mh : ℝ) / 3) := hnexp.trans (Real.exp_le_exp.2 (by linarith))
  set h₂ := min (hRate θlo) (hRate θhi) with hh₂def
  refine (partB h2 hlo0 hlo hhi).trans ?_
  rw [← hh₂def]
  apply mul_le_mul_of_nonneg_right _ hN0
  rcases eq_or_lt_of_le hsn with heq | hlt
  · rw [heq, Nat.sub_self]; simp only [Nat.cast_zero, zero_mul, mul_zero]; positivity
  · have hDl := hlarge hlt
    rw [le_div_iff₀ (by positivity)]
    have hns : ((n - s : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n s
    have e1 : Real.exp (-(Dk n d s * h₂)) ≤ Real.exp (1 - (a + 3) * mh) := by
      apply Real.exp_le_exp.2
      have : h₂ * (L * mh - 1) ≤ h₂ * Dk n d s := mul_le_mul_of_nonneg_left hDl hh₂.le
      nlinarith
    have e2 : (n : ℝ) * n * n ≤ Real.exp (3 * ((mh : ℝ) / 3)) := by
      rw [show 3 * ((mh : ℝ) / 3) = (mh : ℝ) / 3 + (mh : ℝ) / 3 + (mh : ℝ) / 3 by ring, Real.exp_add,
        Real.exp_add]
      exact mul_le_mul (mul_le_mul hnexp' hnexp' hn0.le (Real.exp_pos _).le) hnexp' hn0.le (by positivity)
    have h6 : (6 : ℝ) ≤ Real.exp 2 * Real.exp 1 := by
      rw [← Real.exp_add]
      have := Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3)
      norm_num at this ⊢; linarith
    have hpos := Real.exp_pos (-(Dk n d s * h₂))
    calc (n : ℝ) * (((n - s : ℕ) : ℝ) * (3 * Real.exp (-(Dk n d s * h₂)))) * (2 * n)
        ≤ 6 * ((n : ℝ) * n * n) * Real.exp (1 - (a + 3) * mh) := by
          have : ((n - s : ℕ) : ℝ) * Real.exp (-(Dk n d s * h₂)) ≤ n * Real.exp (1 - (a + 3) * mh) :=
            mul_le_mul hns e1 hpos.le hn0.le
          nlinarith
      _ ≤ 6 * Real.exp (3 * ((mh : ℝ) / 3)) * Real.exp (1 - (a + 3) * mh) := by gcongr
      _ ≤ Real.exp 2 * Real.exp 1 * Real.exp (3 * ((mh : ℝ) / 3)) * Real.exp (1 - (a + 3) * mh) := by gcongr
      _ = Real.exp (2 + 1 + 3 * ((mh : ℝ) / 3) + (1 - (a + 3) * mh)) := by simp only [Real.exp_add]
      _ ≤ Real.exp (-(a * m)) := by
          apply Real.exp_le_exp.2
          have hmh2 : (2 : ℝ) ≤ mh := by exact_mod_cast hm2.trans hmh
          have := mul_le_mul_of_nonneg_left hmm ha.le
          nlinarith

/-- The numeric core of part C: `(s² · 3 C_s e^{−h₁ D})^k ≤ e^{−h₁ η₁ D_m²/4}`. -/
theorem stage_C_num {s k : ℕ} {Cs K₃ L h₁ η₁ D Dm mh : ℝ} (hs1 : 1 ≤ (s : ℝ)) (hsR : (s : ℝ) ≤ 2 * L * mh ^ 2)
    (hCs : Cs ≤ 10 * Real.exp K₃ * s) (hCs0 : 0 ≤ Cs) (hL1 : 1 ≤ L) (hmh : 0 ≤ mh) (hh₁ : 0 < h₁)
    (hpoly : 30 * Real.exp K₃ * (2 * L) ^ 3 * mh ^ 6 ≤ Real.exp (h₁ * D / 2))
    (hk : η₁ * D / 2 ≤ k) (hD : 0 ≤ D) (hη0 : 0 ≤ η₁) (hDm0 : 0 ≤ Dm) (hDmD : Dm ≤ D) :
    (s : ℝ) ^ k * (s : ℝ) ^ k * (3 * Cs * Real.exp (-(h₁ * D))) ^ k ≤ Real.exp (-(h₁ * η₁ / 4 * Dm ^ 2)) := by
  have hbase : (s : ℝ) * s * (3 * Cs * Real.exp (-(h₁ * D))) ≤ Real.exp (-(h₁ * D / 2)) := by
    have h1 : (s : ℝ) * s * (3 * Cs) ≤ 30 * Real.exp K₃ * (2 * L) ^ 3 * mh ^ 6 := by
      have hs3 : (s : ℝ) ^ 3 ≤ (2 * L * mh ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hsR 3
      have : (s : ℝ) * s * (3 * Cs) ≤ 30 * Real.exp K₃ * (s : ℝ) ^ 3 := by
        have := mul_le_mul_of_nonneg_left hCs (show (0 : ℝ) ≤ 3 * (s * s) by positivity)
        nlinarith
      calc (s : ℝ) * s * (3 * Cs) ≤ 30 * Real.exp K₃ * (s : ℝ) ^ 3 := this
        _ ≤ 30 * Real.exp K₃ * (2 * L * mh ^ 2) ^ 3 := by gcongr
        _ = _ := by ring
    calc (s : ℝ) * s * (3 * Cs * Real.exp (-(h₁ * D)))
        = (s : ℝ) * s * (3 * Cs) * Real.exp (-(h₁ * D)) := by ring
      _ ≤ Real.exp (h₁ * D / 2) * Real.exp (-(h₁ * D)) :=
          mul_le_mul_of_nonneg_right (h1.trans hpoly) (Real.exp_pos _).le
      _ = Real.exp (-(h₁ * D / 2)) := by rw [← Real.exp_add]; ring_nf
  rw [← mul_pow, ← mul_pow]
  have hb0 : 0 ≤ (s : ℝ) * s * (3 * Cs * Real.exp (-(h₁ * D))) := by positivity
  calc ((s : ℝ) * s * (3 * Cs * Real.exp (-(h₁ * D)))) ^ k
      ≤ Real.exp (-(h₁ * D / 2)) ^ k := pow_le_pow_left₀ hb0 hbase k
    _ = Real.exp (k * -(h₁ * D / 2)) := by rw [← Real.exp_natCast_mul]
    _ ≤ Real.exp (-(h₁ * η₁ / 4 * Dm ^ 2)) := by
        apply Real.exp_le_exp.2
        have hDsq : Dm ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hDm0 hDmD 2
        have h1 : h₁ * D / 2 * (η₁ * D / 2) ≤ h₁ * D / 2 * k := mul_le_mul_of_nonneg_left hk (by positivity)
        have h2 : h₁ * η₁ / 4 * Dm ^ 2 ≤ h₁ * η₁ / 4 * D ^ 2 :=
          mul_le_mul_of_nonneg_left hDsq (by positivity)
        nlinarith

/-- **One stage, all parts.** -/
theorem stage_bound {d m mh s : ℕ} {η₁ θlo θhi h₁ K₃ L a : ℝ}
    (h2 : 2 * d ≤ n - 1) (hl0 : 0 < lamR n d) (hlo0 : 0 < θlo) (hlo : θlo < 1) (hhi : 1 < θhi)
    (hh₂ : 0 < min (hRate θlo) (hRate θhi)) (hh₂1 : min (hRate θlo) (hRate θhi) ≤ 1)
    (hη0 : 0 < η₁) (hη1 : η₁ ≤ 1) (hη64 : η₁ ≤ 1 / 64) (hh₁ : 0 < h₁) (ha : 0 < a)
    (hL1 : 1 ≤ L) (hL2 : a + 3 ≤ η₁ ^ 2 * L / 3) (hL3 : a + 3 ≤ min (hRate θlo) (hRate θhi) * L)
    (hm2 : 2 ≤ m) (hmh : m ≤ mh) (hmhn : mh ≤ n) (hnexp : (n : ℝ) ≤ Real.exp ((m : ℝ) / 3))
    (hs : s = min n ⌈L * mh / lamR n d⌉₊) (hD1 : 1 ≤ Dk n d mh) (hηD : 2 ≤ η₁ * Dk n d mh)
    (hpoly : 30 * Real.exp K₃ * (2 * L) ^ 3 * (mh : ℝ) ^ 6 ≤ Real.exp (h₁ * Dk n d mh / 2))
    (hKF : ∀ J : Finset (Fin n), J ⊆ suffix n s → (J.card : ℝ) ≤ η₁ * Dk n d s → (J.card : ℝ) ≤ Dk n d mh / 64 →
      ∀ kj : Fin n → ℕ, (∀ j ∈ J, mh ≤ kj j ∧ kj j ≤ s ∧ j ∈ suffix n (kj j)) →
        (cnt n d (fun A => Typ d η₁ s A ∧ ∀ j ∈ J, Extreme d θlo θhi A j (kj j)) : ℝ) ≤
          (∏ j ∈ J, 3 * (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1)) * Real.exp (-(h₁ * Dk n d (kj j)))) *
            (regAdj n d).card) :
    ∑ G ∈ regAdj n d, orderTerm d η₁ θlo θhi s ⌊η₁ * Dk n d mh⌋₊ mh G ≤
      (Real.exp (-(a * m)) / n + Real.exp (-(h₁ * η₁ / 4 * Dk n d m ^ 2))) * (regAdj n d).card := by
  obtain ⟨hmhs, hsn, hsR, hDsle, hlarge⟩ := stage_facts h2 hl0 hL1 hm2 hmh hmhn hs hD1
  have hN0 : (0 : ℝ) ≤ (regAdj n d).card := by positivity
  have hA := stage_A h2 hη0 hη1 ha hL2 hm2 hmh hmhn hnexp hsn hlarge
  have hB := stage_B h2 hlo0 hlo hhi hh₂ hh₂1 ha hL3 hm2 hmh hmhn hnexp hsn hlarge
  set k := ⌊η₁ * Dk n d mh⌋₊ with hk
  set Cs := 2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1) with hCs
  have hDmhDs : Dk n d mh ≤ Dk n d s := Dk_mono hmhs
  have hk1 : (k : ℝ) ≤ η₁ * Dk n d s :=
    (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_left hDmhDs hη0.le)
  have hk2 : (k : ℝ) ≤ Dk n d mh / 64 := (Nat.floor_le (by positivity)).trans (by nlinarith)
  have hC := partC (by positivity) hKF hh₁.le hk1 hk2
  have hmhs' : (mh : ℝ) ≤ s := by exact_mod_cast hmhs
  have hmh2 : (2 : ℝ) ≤ mh := by exact_mod_cast hm2.trans hmh
  have hCsle : Cs ≤ 10 * Real.exp K₃ * s := by
    have hsq : Real.sqrt (Dk n d s) ≤ s := by
      calc Real.sqrt (Dk n d s) ≤ Real.sqrt s := Real.sqrt_le_sqrt hDsle
        _ ≤ s := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
    rw [hCs]; have := Real.exp_pos K₃; nlinarith
  have hkge : η₁ * Dk n d mh / 2 ≤ k := by
    have := Nat.lt_floor_add_one (η₁ * Dk n d mh)
    rw [← hk] at this; linarith
  have hCn := stage_C_num (by linarith) hsR hCsle (by positivity) hL1 (by linarith) hh₁ hpoly hkge
    (by linarith) hη0.le (Dk_nonneg n d m) (Dk_mono hmh)
  have hC' := hC.trans (mul_le_mul_of_nonneg_right hCn hN0)
  rw [orderTerm_sum]
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast (hm2.trans hmh).trans hmhn
    linarith
  have hsplit : Real.exp (-(a * m)) / n = Real.exp (-(a * m)) / (2 * n) + Real.exp (-(a * m)) / (2 * n) := by
    field_simp; ring
  rw [add_mul, hsplit, add_mul]
  linarith

theorem hRate_le_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : hRate θ ≤ 1 := by
  unfold hRate
  have := Real.log_neg h0 h1
  nlinarith

open Classical in
/-- **ORDER (IV.6)**, proved from `order_det` (first failure), HYP and KFOLD-λ, with `c₁ = h₁ η₁/4`. -/
theorem order_main (ε K ηZ δZ B : ℚ) (hD : Design ε K ηZ δZ B) (a : ℝ) (ha : 0 < a) :
    ∃ η₁s : ℝ, 0 < η₁s ∧ ∀ η₁, 0 < η₁ → η₁ ≤ η₁s → ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ m₀ : ℕ,
      ∀ Θ : FullParams, Θ.ε = ε → Θ.K = K → Θ.ηZ = ηZ → Θ.δZ = δZ → Θ.B = B → m₀ ≤ Θ.m₁ →
        ∀ n d, 2 * d ≤ n - 1 → ∀ m : ℕ, m₀ ≤ m → 3 * (Nat.log 2 n + 1) ≤ m →
          6 * (B : ℝ) * (m : ℝ) ^ ((1 : ℝ) / 8) ≤ Dk n d m →
            (cnt n d (fun A => ¬ OrderGood Θ n d η₁ m A) : ℝ) ≤
              (Real.exp (-(a * m)) + n * Real.exp (-(c₁ * Dk n d m ^ 2))) * (regAdj n d).card := by
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hD.ε_pos
  have hε8 : (ε : ℝ) ≤ 1 / 8 := by
    have h := (Rat.cast_le (K := ℝ)).2 hD.ε_le; push_cast at h; exact h
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hD.K_ge
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hD.B_pos
  set θlo : ℝ := 17 * (ε : ℝ) / 16 with hθlo
  set θhi : ℝ := (K : ℝ) - 1 / 16 with hθhi
  have hlo0 : 0 < θlo := by positivity
  have hlo1 : θlo < 1 := by linarith
  have hhi1 : 1 < θhi := by linarith
  obtain ⟨h₁, hh₁, η₁k, hη₁k, hKF⟩ := kfold_main (1 / 8) (6 * (B : ℝ)) θlo θhi (by norm_num) (by norm_num)
    (by positivity) hlo0 (by linarith) (by linarith)
  have hh₂ : 0 < min (hRate θlo) (hRate θhi) :=
    lt_min (hRate_pos hlo0 hlo1.ne) (hRate_pos (by linarith) hhi1.ne')
  have hh₂1 : min (hRate θlo) (hRate θhi) ≤ 1 := (min_le_left _ _).trans (hRate_le_one hlo0 hlo1)
  refine ⟨min (min η₁k ((ε : ℝ) / 16)) (min (1 / (16 * (K : ℝ))) (1 / 64)), by positivity,
    fun η₁ hη0 hη => ?_⟩
  have hηk : η₁ ≤ η₁k := hη.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hηε : η₁ ≤ (ε : ℝ) / 16 := hη.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hηK' : η₁ ≤ 1 / (16 * (K : ℝ)) := hη.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη64 : η₁ ≤ 1 / 64 := hη.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηK : η₁ * K ≤ 1 / 16 := by
    rw [le_div_iff₀ (by positivity)] at hηK'; nlinarith
  have hη1 : η₁ ≤ 1 := by linarith
  obtain ⟨K₃, m₀k, hKF'⟩ := hKF η₁ hη0 hηk
  set L := max 1 (max (3 * (a + 3) / η₁ ^ 2) ((a + 3) / min (hRate θlo) (hRate θhi))) with hL
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL2 : a + 3 ≤ η₁ ^ 2 * L / 3 := by
    have : 3 * (a + 3) / η₁ ^ 2 ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ (by positivity)] at this; linarith
  have hL3 : a + 3 ≤ min (hRate θlo) (hRate θhi) * L := by
    have : (a + 3) / min (hRate θlo) (hRate θhi) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hh₂] at this; linarith
  obtain ⟨A₁, hA₁0, hA₁⟩ := poly_le_exp_eighth' (c := 30 * Real.exp K₃ * (2 * L) ^ 3) (β := 3 * h₁ * (B : ℝ))
    (by positivity) (by positivity)
  set T1 := A₁ ^ 8 with hT1
  set T2 := (2 / (6 * (B : ℝ) * η₁)) ^ 8 with hT2
  set T3 := (1 / (6 * (B : ℝ))) ^ 8 with hT3
  refine ⟨h₁ * η₁ / 4, by positivity,
    max (max m₀k 2) (max ⌈T1⌉₊ (max ⌈T2⌉₊ ⌈T3⌉₊)), ?_⟩
  intro Θ hεΘ hKΘ _ _ _ _ n d h2 m hm hlog hBm
  have hm2 : 2 ≤ m := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hm)
  have hmk : m₀k ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hm)
  have hmT : ∀ T : ℝ, (T = T1 ∨ T = T2 ∨ T = T3) → T ≤ m := by
    intro T hT
    have h1 : ⌈T1⌉₊ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm)
    have h2' : ⌈T2⌉₊ ≤ m :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
    have h3 : ⌈T3⌉₊ ≤ m :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
    rcases hT with rfl | rfl | rfl
    · exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    · exact (Nat.le_ceil _).trans (by exact_mod_cast h2')
    · exact (Nat.le_ceil _).trans (by exact_mod_cast h3)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hDm0 : 0 < Dk n d m := lt_of_lt_of_le (by positivity) hBm
  have hl0 : 0 < lamR n d := by
    have : 0 < lamR n d * ((m - 1 : ℕ) : ℝ) := hDm0
    exact pos_of_mul_pos_left this (by positivity)
  have hnexp := n_le_exp hlog
  -- Θ's thresholds are the design ones
  have hεΘ' : (Θ.ε : ℝ) = ε := by rw [hεΘ]
  have hKΘ' : (Θ.K : ℝ) = K := by rw [hKΘ]
  have hΘε : 0 < Θ.ε := by rw [hεΘ]; exact hD.ε_pos
  have hΘK : 2 ≤ Θ.K := by rw [hKΘ]; exact hD.K_ge
  -- the per-stage bound
  have hstage : ∀ mh ∈ Icc m n, ∑ G ∈ regAdj n d, orderTerm d η₁ θlo θhi (min n ⌈L * mh / lamR n d⌉₊)
      ⌊η₁ * Dk n d mh⌋₊ mh G ≤
        (Real.exp (-(a * m)) / n + Real.exp (-(h₁ * η₁ / 4 * Dk n d m ^ 2))) * (regAdj n d).card := by
    intro mh hmh
    obtain ⟨hmmh, hmhn⟩ := mem_Icc.1 hmh
    have hmh0 : (0 : ℝ) ≤ mh := Nat.cast_nonneg _
    have hmhm : (m : ℝ) ≤ mh := by exact_mod_cast hmmh
    have hBmh := eighth_le_D hB0.le hm2 hmmh hBm
    have h8 : ∀ A : ℝ, 0 ≤ A → A ^ 8 ≤ m → A ≤ (mh : ℝ) ^ ((1 : ℝ) / 8) := fun A hA hAm =>
      eighth_ge hA (hAm.trans hmhm)
    have hD1 : 1 ≤ Dk n d mh := by
      have := h8 (1 / (6 * (B : ℝ))) (by positivity) (hmT _ (Or.inr (Or.inr rfl)))
      rw [div_le_iff₀ (by positivity)] at this; nlinarith
    have hηD : 2 ≤ η₁ * Dk n d mh := by
      have := h8 (2 / (6 * (B : ℝ) * η₁)) (by positivity) (hmT _ (Or.inr (Or.inl rfl)))
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
    have hpoly : 30 * Real.exp K₃ * (2 * L) ^ 3 * (mh : ℝ) ^ 6 ≤ Real.exp (h₁ * Dk n d mh / 2) := by
      have hT : A₁ ≤ (mh : ℝ) ^ ((1 : ℝ) / 8) := h8 _ hA₁0 (hmT _ (Or.inl rfl))
      refine (hA₁ _ hmh0 hT).trans (Real.exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_left hBmh (le_of_lt (half_pos hh₁))
      linarith
    exact stage_bound h2 hl0 hlo0 hlo1 hhi1 hh₂ hh₂1 hη0 hη1 hη64 hh₁ ha hL1 hL2 hL3 hm2 hmmh hmhn hnexp rfl
      hD1 hηD hpoly (hKF' n d h2 mh _ (hmk.trans hmmh)
        (stage_facts h2 hl0 hL1 hm2 hmmh hmhn rfl hD1).1 (min_le_left _ _) hBmh)
  -- the union over stages
  have hpt := fun G => order_pointwise Θ d hΘε hΘK hη0.le (by rw [hεΘ']; exact hηε)
    (by rw [hKΘ']; exact hηK) h2 hl0 hm2 (fun mh => min n ⌈L * mh / lamR n d⌉₊) G
  rw [hεΘ', hKΘ'] at hpt
  rw [cnt_eq_sum]
  calc ∑ G ∈ regAdj n d, (if ¬ OrderGood Θ n d η₁ m G then (1 : ℝ) else 0)
      ≤ ∑ G ∈ regAdj n d, ∑ mh ∈ Icc m n, orderTerm d η₁ θlo θhi (min n ⌈L * mh / lamR n d⌉₊)
          ⌊η₁ * Dk n d mh⌋₊ mh G := sum_le_sum fun G _ => hpt G
    _ = ∑ mh ∈ Icc m n, ∑ G ∈ regAdj n d, orderTerm d η₁ θlo θhi (min n ⌈L * mh / lamR n d⌉₊)
          ⌊η₁ * Dk n d mh⌋₊ mh G := sum_comm
    _ ≤ ∑ _mh ∈ Icc m n, (Real.exp (-(a * m)) / n + Real.exp (-(h₁ * η₁ / 4 * Dk n d m ^ 2))) *
          (regAdj n d).card := sum_le_sum hstage
    _ ≤ (Real.exp (-(a * m)) + n * Real.exp (-(h₁ * η₁ / 4 * Dk n d m ^ 2))) * (regAdj n d).card := by
        rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
        rcases Nat.lt_or_ge n m with hnm | hnm
        · rw [show n + 1 - m = 0 by omega]; simp only [Nat.cast_zero, zero_mul]; positivity
        · have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          have hc : ((n + 1 - m : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n + 1 - m ≤ n by omega)
          have hN0 : (0 : ℝ) ≤ (regAdj n d).card := by positivity
          have he : 0 ≤ Real.exp (-(a * m)) / n + Real.exp (-(h₁ * η₁ / 4 * Dk n d m ^ 2)) := by positivity
          calc ((n + 1 - m : ℕ) : ℝ) * ((Real.exp (-(a * m)) / n + Real.exp (-(h₁ * η₁ / 4 * Dk n d m ^ 2))) *
                (regAdj n d).card)
              ≤ n * ((Real.exp (-(a * m)) / n + Real.exp (-(h₁ * η₁ / 4 * Dk n d m ^ 2))) *
                (regAdj n d).card) := mul_le_mul_of_nonneg_right hc (by positivity)
            _ = _ := by field_simp

end Rare

end RegularSampling
