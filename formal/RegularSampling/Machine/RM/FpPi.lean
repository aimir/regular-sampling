/-
  Certified numerics on the machine: `det · (2π)^m` for `F_p` (layout `HS 96 24`).

  With `N = P'` (`40`): `piApx N = pnZ N / pdN N` (`piApx_eq`), where `pdN N = ∏_{j<N} (2j+1) · 5^{2N−1} 239^{2N−1}`
  and `pnZ N = Σ_{n<N} (−1)^n ∏_{j<N, j≠n} (2j+1) · (16 · 5^{2(N−1−n)} 239^{2N−1} − 4 · 239^{2(N−1−n)} 5^{2N−1})`
  (the terms of `atS 5`, `atS 239` over the common denominator). Then `fpV = Vn/Vd` with `Vn = D (2 pnZ)^m` and
  `Vd = (4^N pdN)^m` (`fpV_eq`). The block `piP` writes `pnZ` (`70`), `pdN` (`71`), `Vn` (`72`), `Vd` (`73`).
-/
import RegularSampling.Machine.RM.FpExpo

namespace RegularSampling

namespace RM

namespace HL

open Num Finset

/-! ### Math -/

/-- The common denominator of `piApx N`. -/
def pdN (N : ℕ) : ℕ := (∏ j ∈ range N, (2 * j + 1)) * 5 ^ (2 * N - 1) * 239 ^ (2 * N - 1)

/-- The numerator of `piApx N` over `pdN N`. -/
def pnZ (N : ℕ) : ℤ := ∑ n ∈ range N, (-1) ^ n * (∏ j ∈ range N, if j = n then (1 : ℤ) else 2 * j + 1) *
  (16 * 5 ^ (2 * (N - 1 - n)) * 239 ^ (2 * N - 1) - 4 * 239 ^ (2 * (N - 1 - n)) * 5 ^ (2 * N - 1))

theorem pdN_pos (N : ℕ) : 0 < pdN N := by
  unfold pdN; exact Nat.mul_pos (Nat.mul_pos (prod_pos fun j _ => by omega) (by positivity)) (by positivity)

theorem prod_odd_split {N n : ℕ} (hn : n < N) :
    (∏ j ∈ range N, ((2 : ℚ) * j + 1)) = (2 * n + 1) * ∏ j ∈ range N, (if j = n then (1 : ℚ) else 2 * j + 1) := by
  have hm : n ∈ range N := mem_range.2 hn
  rw [prod_eq_mul_prod_sdiff_singleton_of_mem hm, prod_eq_mul_prod_sdiff_singleton_of_mem hm]
  rw [if_pos (rfl : n = n), one_mul]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [if_neg (fun h => (mem_sdiff.1 hj).2 (mem_singleton.2 h))]

/-- **`piApx` as a fraction of integers.** -/
theorem piApx_eq {N : ℕ} (hN : 1 ≤ N) : piApx N = (pnZ N : ℚ) / (pdN N : ℚ) := by
  have hd : (0 : ℚ) < pdN N := by exact_mod_cast pdN_pos N
  rw [eq_div_iff hd.ne']
  unfold piApx atS pnZ pdN
  push_cast
  rw [mul_sum, mul_sum, ← sum_sub_distrib, sum_mul]
  refine sum_congr rfl fun n hn => ?_
  have hn' : n < N := mem_range.1 hn
  have h5 : (5 : ℚ) ^ (2 * N - 1) = 5 ^ (2 * n + 1) * 5 ^ (2 * (N - 1 - n)) := by
    rw [← pow_add]; congr 1; omega
  have h239 : (239 : ℚ) ^ (2 * N - 1) = 239 ^ (2 * n + 1) * 239 ^ (2 * (N - 1 - n)) := by
    rw [← pow_add]; congr 1; omega
  rw [prod_odd_split hn', h5, h239]
  have h1 : (0 : ℚ) < 2 * n + 1 := by positivity
  field_simp

/-- **`fpV` as a fraction of integers**: `D (2 pnZ)^m / (4^N pdN)^m` with `N = p + L`. -/
theorem fpV_eq {m : ℕ} (c₀ L : ℕ) (y : Fin m → ℕ) (p : ℕ) (hN : 1 ≤ p + L) :
    fpV c₀ L y p = ((fpD c₀ L y p * (2 * pnZ (p + L)) ^ m : ℤ) : ℚ) /
      (((4 ^ (p + L) * pdN (p + L)) ^ m : ℕ) : ℚ) := by
  have hd : (0 : ℚ) < pdN (p + L) := by exact_mod_cast pdN_pos _
  unfold fpV
  rw [piApx_eq hN]
  have h2 : (2 : ℚ) ^ (2 * (p + L) * m) = (4 ^ (p + L)) ^ m := by
    rw [pow_mul, pow_mul]; norm_num
  rw [h2]
  push_cast
  rw [mul_pow, div_pow, mul_pow, mul_pow, mul_div_assoc', div_mul_div_comm]

/-! ### Expressions -/

/-- `2N − 1`. -/
def e2N : E := qs (qm (qc 2) (qv 40)) (qc 1)
/-- `2 ℓ₀ + 1` for the innermost local `ℓ₀`. -/
def oddE : E := qa (qm (qc 2) (qL 0)) (qc 1)
/-- `pdN N`. -/
def pdE : E := qm (qm (qP (qv 40) oddE) (qP e2N (qc 5))) (qP e2N (qc 239))
/-- `(−1)^n`. -/
def sgnE : E := qI (qo (qL 0) (qc 2)) (qc (-1)) (qc 1)
/-- `∏_{j<N, j≠n} (2j+1)`. -/
def prE : E := qP (qv 40) (qI (qe (qL 0) (qL 1)) (qc 1) oddE)
/-- `2 (N − 1 − n)`. -/
def e1E : E := qm (qc 2) (qs (qs (qv 40) (qc 1)) (qL 0))
/-- `pnZ N`. -/
def pnE : E := qS (qv 40) (qm (qm sgnE prE)
  (qs (qm (qc 16) (qm (qP e1E (qc 5)) (qP e2N (qc 239)))) (qm (qc 4) (qm (qP e1E (qc 239)) (qP e2N (qc 5))))))
/-- `Vn = D (2 Pn)^m`. -/
def vnE : E := qm (qv 43) (qP (qv 0) (qm (qc 2) (qv 70)))
/-- `Vd = (4^N Pd)^m`. -/
def vdE : E := qP (qv 0) (qm (qP (qv 40) (qc 4)) (qv 71))

section Vals

variable {ρ : List ℤ} {σ : St 96 24} {N : ℕ}

theorem ev_e2N (h40 : σ.s 40 = N) (hN : 1 ≤ N) : e2N.ev ρ σ = ((2 * N - 1 : ℕ) : ℤ) := by
  simp only [e2N, ev_qs, ev_qm, ev_qc, ev_qv, h40]; rw [Nat.cast_sub (by omega)]; push_cast; ring

theorem ev_oddE (x : ℤ) : oddE.ev (x :: ρ) σ = 2 * x + 1 := by
  simp only [oddE, ev_qa, ev_qm, ev_qc, ev_qL, List.getD_cons_zero]

theorem ev_pdE (h40 : σ.s 40 = N) (hN : 1 ≤ N) : pdE.ev ρ σ = (pdN N : ℤ) := by
  simp only [pdE, ev_qm, ev_qP, ev_qv, h40, ev_e2N h40 hN, ev_oddE, ev_qc, Int.toNat_natCast, prod_const,
    card_range, pdN]
  push_cast; ring

theorem ev_sgnE (n : ℕ) : sgnE.ev ((n : ℤ) :: ρ) σ = (-1) ^ n := by
  simp only [sgnE, ev_qI, ev_qo, ev_qL, ev_qc, List.getD_cons_zero]
  rw [neg_one_pow_eq, show ((n : ℤ) % 2) = ((n % 2 : ℕ) : ℤ) by omega]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> simp

theorem ev_prE (h40 : σ.s 40 = N) (n : ℕ) :
    prE.ev ((n : ℤ) :: ρ) σ = ∏ j ∈ range N, if j = n then (1 : ℤ) else 2 * j + 1 := by
  simp only [prE, ev_qP, ev_qv, h40, Int.toNat_natCast]
  refine prod_congr rfl fun j _ => ?_
  simp only [ev_qI, ev_qe, ev_qL, ev_qc, List.getD_cons_zero, List.getD_cons_succ, ev_oddE, Nat.cast_inj]
  by_cases h : j = n
  · rw [if_pos h, if_pos one_ne_zero, if_pos h]
  · rw [if_neg h, if_neg (by simp), if_neg h]

theorem ev_e1E (h40 : σ.s 40 = N) {n : ℕ} (hn : n < N) :
    e1E.ev ((n : ℤ) :: ρ) σ = ((2 * (N - 1 - n) : ℕ) : ℤ) := by
  simp only [e1E, ev_qm, ev_qs, ev_qc, ev_qv, ev_qL, List.getD_cons_zero, h40]
  rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

theorem ev_pnE (h40 : σ.s 40 = N) (hN : 1 ≤ N) : pnE.ev ρ σ = pnZ N := by
  simp only [pnE, ev_qS, ev_qv, h40, Int.toNat_natCast, pnZ]
  refine sum_congr rfl fun n hn => ?_
  have hn' : n < N := mem_range.1 hn
  simp only [ev_qm, ev_qs, ev_qc, ev_qP, ev_sgnE, ev_prE h40, ev_e1E h40 hn', ev_e2N h40 hN, Int.toNat_natCast,
    prod_const, card_range]
  ring

theorem ev_vnE {m : ℕ} {D Pn : ℤ} (h0 : σ.s 0 = m) (h43 : σ.s 43 = D) (h70 : σ.s 70 = Pn) :
    vnE.ev ρ σ = D * (2 * Pn) ^ m := by
  simp only [vnE, ev_qm, ev_qP, ev_qv, ev_qc, h0, h43, h70, Int.toNat_natCast, prod_const, card_range]

theorem ev_vdE {m Pd : ℕ} (h0 : σ.s 0 = m) (h40 : σ.s 40 = N) (h71 : σ.s 71 = Pd) :
    vdE.ev ρ σ = ((4 ^ N * Pd) ^ m : ℕ) := by
  simp only [vdE, ev_qm, ev_qP, ev_qv, ev_qc, h0, h40, h71, Int.toNat_natCast, prod_const, card_range]
  push_cast; ring

end Vals

/-! ### Side conditions -/

/-- The size hypotheses of the `π` block. -/
structure PiB (N m : ℕ) (D : ℤ) (K μ : ℕ) : Prop where
  hN : 1 ≤ N
  hμ1 : 1 ≤ μ
  hKμ : K ≤ 2 ^ μ
  hK : 2 * N ≤ K
  hmK : m ≤ K
  hc : 239 + N ≤ 2 ^ μ
  hD : |D| ≤ 2 ^ μ
  hPn : |pnZ N| ≤ 2 ^ μ
  hPd : pdN N ≤ 2 ^ μ

section Side

variable {N m : ℕ} {D : ℤ} {K μ L : ℕ} {σ : St 96 24} {ρ : List ℤ}

theorem PiB.lit (B : PiB N m D K μ) {v : ℕ} (hv : v ≤ 239 + N) : |(v : ℤ)| ≤ 2 ^ μ := leaf_nat (le_trans hv B.hc)

theorem PiB.l1 (B : PiB N m D K μ) : |(1 : ℤ)| ≤ 2 ^ μ := by simpa using B.lit (v := 1) (by omega)
theorem PiB.l2 (B : PiB N m D K μ) : |(2 : ℤ)| ≤ 2 ^ μ := by simpa using B.lit (v := 2) (by omega)
theorem PiB.l4 (B : PiB N m D K μ) : |(4 : ℤ)| ≤ 2 ^ μ := by simpa using B.lit (v := 4) (by omega)
theorem PiB.l5 (B : PiB N m D K μ) : |(5 : ℤ)| ≤ 2 ^ μ := by simpa using B.lit (v := 5) (by omega)
theorem PiB.l16 (B : PiB N m D K μ) : |(16 : ℤ)| ≤ 2 ^ μ := by simpa using B.lit (v := 16) (by omega)
theorem PiB.l239 (B : PiB N m D K μ) : |(239 : ℤ)| ≤ 2 ^ μ := by simpa using B.lit (v := 239) (by omega)
theorem PiB.lN (B : PiB N m D K μ) : |(N : ℤ)| ≤ 2 ^ μ := B.lit (by omega)

theorem Sd_e2N (B : PiB N m D K μ) (h40 : σ.s 40 = N) : e2N.Sd L K μ ρ σ := by
  simp only [e2N, Sd_qs, Sd_qm, Sd_qc, Sd_qv, h40]; exact ⟨⟨B.l2, B.lN⟩, B.l1⟩

theorem Sd_oddE (B : PiB N m D K μ) : oddE.Sd L K μ ρ σ := by
  simp only [oddE, Sd_qa, Sd_qm, Sd_qc, Sd_qL, and_true]; exact ⟨B.l2, B.l1⟩

theorem Sd_pow5 (B : PiB N m D K μ) {e : E} (he : e.Sd L K μ ρ σ) {k : ℕ} (hk : e.ev ρ σ = (k : ℤ)) (hkK : k ≤ K)
    {c : ℤ} (hc : |c| ≤ 2 ^ μ) : (qP e (qc c)).Sd L K μ ρ σ := by
  simp only [Sd_qP, Sd_qc, hk, Int.toNat_natCast]; exact ⟨he, hkK, fun _ _ => hc⟩

theorem Sd_pdE (B : PiB N m D K μ) (h40 : σ.s 40 = N) : pdE.Sd L K μ ρ σ := by
  have hK := B.hK
  simp only [pdE, Sd_qm]
  refine ⟨⟨?_, Sd_pow5 B (Sd_e2N B h40) (ev_e2N h40 B.hN) (by omega) B.l5⟩,
    Sd_pow5 B (Sd_e2N B h40) (ev_e2N h40 B.hN) (by omega) B.l239⟩
  simp only [Sd_qP, Sd_qv, ev_qv, h40, Int.toNat_natCast]
  exact ⟨B.lN, by omega, fun _ _ => Sd_oddE B⟩

theorem Sd_sgnE (B : PiB N m D K μ) : sgnE.Sd L K μ ρ σ := by
  simp only [sgnE, Sd_qI, Sd_qo, Sd_qL, Sd_qc, ev_qc, true_and]
  exact ⟨⟨B.l2, by norm_num⟩, fun _ => by simpa using B.l1, fun _ => B.l1⟩

theorem Sd_prE (B : PiB N m D K μ) (h40 : σ.s 40 = N) : prE.Sd L K μ ρ σ := by
  have hK := B.hK
  simp only [prE, Sd_qP, Sd_qv, ev_qv, h40, Int.toNat_natCast, Sd_qI, Sd_qe, Sd_qL, Sd_qc, true_and]
  exact ⟨B.lN, by omega, fun _ _ => ⟨fun _ => B.l1, fun _ => Sd_oddE B⟩⟩

theorem Sd_e1E (B : PiB N m D K μ) (h40 : σ.s 40 = N) : e1E.Sd L K μ ρ σ := by
  simp only [e1E, Sd_qm, Sd_qs, Sd_qc, Sd_qv, Sd_qL, h40, and_true]; exact ⟨B.l2, B.lN, B.l1⟩

theorem Sd_pnE (B : PiB N m D K μ) (h40 : σ.s 40 = N) : pnE.Sd L K μ [] σ := by
  have hK := B.hK
  simp only [pnE, Sd_qS, Sd_qv, ev_qv, h40, Int.toNat_natCast]
  refine ⟨B.lN, by omega, fun n hn => ?_⟩
  have s1 := Sd_pow5 B (Sd_e1E B h40) (ev_e1E h40 hn) (by omega) B.l5 (L := L) (ρ := [(n : ℤ)]) (σ := σ)
  have s2 := Sd_pow5 B (Sd_e1E B h40) (ev_e1E h40 hn) (by omega) B.l239 (L := L) (ρ := [(n : ℤ)]) (σ := σ)
  have s3 := Sd_pow5 B (Sd_e2N B h40) (ev_e2N h40 B.hN) (by omega) B.l239 (L := L) (ρ := [(n : ℤ)]) (σ := σ)
  have s4 := Sd_pow5 B (Sd_e2N B h40) (ev_e2N h40 B.hN) (by omega) B.l5 (L := L) (ρ := [(n : ℤ)]) (σ := σ)
  simp only [Sd_qm, Sd_qs, Sd_qc]
  exact ⟨⟨Sd_sgnE B, Sd_prE B h40⟩, ⟨B.l16, s1, s3⟩, B.l4, s2, s4⟩

theorem Sd_vnE (B : PiB N m D K μ) (h0 : σ.s 0 = m) (h43 : σ.s 43 = D) (h70 : σ.s 70 = pnZ N) :
    vnE.Sd L K μ [] σ := by
  have hm := B.hmK; have hKμ := B.hKμ
  simp only [vnE, Sd_qm, Sd_qP, Sd_qv, Sd_qc, ev_qv, h0, h43, h70, Int.toNat_natCast]
  exact ⟨B.hD, leaf_nat (by omega), hm, fun _ _ => ⟨B.l2, B.hPn⟩⟩

theorem Sd_vdE (B : PiB N m D K μ) (h0 : σ.s 0 = m) (h40 : σ.s 40 = N) (h71 : σ.s 71 = (pdN N : ℤ)) :
    vdE.Sd L K μ [] σ := by
  have hm := B.hmK; have hKμ := B.hKμ; have hK := B.hK
  simp only [vdE, Sd_qm, Sd_qP, Sd_qv, Sd_qc, ev_qv, h0, h40, h71, Int.toNat_natCast]
  exact ⟨leaf_nat (by omega), hm, fun _ _ => ⟨⟨B.lN, by omega, fun _ _ => B.l4⟩, leaf_nat B.hPd⟩⟩

end Side

/-! ### The program -/

/-- **The `π` block**: `pnZ` (`70`), `pdN` (`71`), `Vn` (`72`), `Vd` (`73`). -/
def piP : HS 96 24 :=
  .seq (asgP 70 76 pnE) (.seq (asgP 71 76 pdE) (.seq (asgP 72 76 vnE) (asgP 73 76 vdE)))

theorem pi_chk : pnE.gv 76 = true ∧ pnE.lc 0 = true ∧ 76 + pnE.dep ≤ 96 ∧ pnE.ni = true ∧
    pdE.gv 76 = true ∧ pdE.lc 0 = true ∧ 76 + pdE.dep ≤ 96 ∧ pdE.ni = true ∧
    vnE.gv 76 = true ∧ vnE.lc 0 = true ∧ 76 + vnE.dep ≤ 96 ∧ vnE.ni = true ∧
    vdE.gv 76 = true ∧ vdE.lc 0 = true ∧ 76 + vdE.dep ≤ 96 ∧ vdE.ni = true := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, ?_, rfl⟩ <;>
  simp [pnE, pdE, vnE, vdE, e2N, oddE, sgnE, prE, e1E, qo, qe, qc, qI, qP, qS, qv, qL, qs, qa, qm, Ex.dep]

/-- The bounds on `O` for the `π` block. -/
structure PiO (K μ O : ℕ) : Prop where
  hn : (2 : ℤ) ^ (μ * pnE.WA K) < O
  hd : (2 : ℤ) ^ (μ * pdE.WA K) < O
  hvn : (2 : ℤ) ^ (μ * vnE.WA K) < O
  hvd : (2 : ℤ) ^ (μ * vdE.WA K) < O

/-- A predicate on the variables below `76` outside `w`, and the arrays. -/
def VStable (w : Finset ℕ) (R : St 96 24 → Prop) : Prop :=
  ∀ σ τ, R σ → (∀ y : Fin 96, y.val < 76 → y.val ∉ w → τ.s y = σ.s y) → (∀ B, τ.A B = σ.A B) → R τ

theorem VStable.asg {w : Finset ℕ} {R : St 96 24 → Prop} (hR : VStable w R) (x : Fin 96) (hx : x.val ∈ w) :
    ∀ σ τ, R σ → (∀ y : Fin 96, y.val < 76 → y ≠ x → τ.s y = σ.s y) → τ.A = σ.A → R τ :=
  fun σ τ h hs hA => hR σ τ h (fun y hy hw => hs y hy (by rintro rfl; exact hw hx)) (fun B => congrFun hA B)

/-- The operation count of the `π` block. -/
def piS (K L : ℕ) : ℕ := (pnE.cb K L + 80) + ((pdE.cb K L + 80) + ((vnE.cb K L + 80) + (vdE.cb K L + 80)))

/-- **The `π` block** computes `Vn = D (2 pnZ N)^m` (`72`) and `Vd = (4^N pdN N)^m` (`73`). -/
theorem piP_HT {O : ℕ} (hO1 : 1 ≤ O) {N m : ℕ} {D : ℤ} {K μ L : ℕ} (B : PiB N m D K μ) (HO : PiO K μ O)
    {R : St 96 24 → Prop} (hR : VStable {70, 71, 72, 73} R)
    (hRv : ∀ σ, R σ → σ.s 0 = m ∧ σ.s 40 = N ∧ σ.s 43 = D) :
    HT O L R piP (fun σ => R σ ∧ σ.s 72 = D * (2 * pnZ N) ^ m ∧ σ.s 73 = ((4 ^ N * pdN N) ^ m : ℕ))
      (piS K L) := by
  obtain ⟨ng, nl, nd, nn, dg, dl, dd, dn, vg, vl, vd, vn, wg, wl, wd, wn⟩ := pi_chk
  have a1 : HT O L R (asgP 70 76 pnE) (fun τ => R τ ∧ τ.s 70 = pnZ N) (pnE.cb K L + 80) :=
    asg_HT hO1 76 K 76 70 pnE R R _ ng nl le_rfl nd
      (fun σ h => by
        obtain ⟨-, h40, -⟩ := hRv σ h
        exact ⟨Ex.ok_of_sdW nn B.hμ1 (Ex.envB0 μ) B.hKμ (Sd_pnE B h40) (Ex.envZ0 μ) HO.hn, ev_pnE h40 B.hN, h⟩)
      (hR.asg 70 (by simp))
  have a2 : HT O L (fun τ => R τ ∧ τ.s 70 = pnZ N) (asgP 71 76 pdE)
      (fun τ => (R τ ∧ τ.s 70 = pnZ N) ∧ τ.s 71 = (pdN N : ℤ)) (pdE.cb K L + 80) :=
    asg_HT hO1 76 K 76 71 pdE _ _ _ dg dl le_rfl dd
      (fun σ h => by
        obtain ⟨-, h40, -⟩ := hRv σ h.1
        exact ⟨Ex.ok_of_sdW dn B.hμ1 (Ex.envB0 μ) B.hKμ (Sd_pdE B h40) (Ex.envZ0 μ) HO.hd, ev_pdE h40 B.hN, h⟩)
      (fun σ τ h hs hA => ⟨hR.asg 71 (by simp) σ τ h.1 hs hA, (hs 70 (by decide) (by decide)).trans h.2⟩)
  have a3 : HT O L (fun τ => (R τ ∧ τ.s 70 = pnZ N) ∧ τ.s 71 = (pdN N : ℤ)) (asgP 72 76 vnE)
      (fun τ => (R τ ∧ τ.s 71 = (pdN N : ℤ)) ∧ τ.s 72 = D * (2 * pnZ N) ^ m) (vnE.cb K L + 80) :=
    asg_HT hO1 76 K 76 72 vnE _ _ _ vg vl le_rfl vd
      (fun σ h => by
        obtain ⟨h0, -, h43⟩ := hRv σ h.1.1
        exact ⟨Ex.ok_of_sdW vn B.hμ1 (Ex.envB0 μ) B.hKμ (Sd_vnE B h0 h43 h.1.2) (Ex.envZ0 μ) HO.hvn,
          ev_vnE h0 h43 h.1.2, h.1.1, h.2⟩)
      (fun σ τ h hs hA => ⟨hR.asg 72 (by simp) σ τ h.1 hs hA, (hs 71 (by decide) (by decide)).trans h.2⟩)
  have a4 : HT O L (fun τ => (R τ ∧ τ.s 71 = (pdN N : ℤ)) ∧ τ.s 72 = D * (2 * pnZ N) ^ m) (asgP 73 76 vdE)
      (fun τ => (R τ ∧ τ.s 72 = D * (2 * pnZ N) ^ m) ∧ τ.s 73 = ((4 ^ N * pdN N) ^ m : ℕ)) (vdE.cb K L + 80) :=
    asg_HT hO1 76 K 76 73 vdE _ _ _ wg wl le_rfl wd
      (fun σ h => by
        obtain ⟨h0, h40, -⟩ := hRv σ h.1.1
        exact ⟨Ex.ok_of_sdW wn B.hμ1 (Ex.envB0 μ) B.hKμ (Sd_vdE B h0 h40 h.1.2) (Ex.envZ0 μ) HO.hvd,
          ev_vdE h0 h40 h.1.2, h.1.1, h.2⟩)
      (fun σ τ h hs hA => ⟨hR.asg 73 (by simp) σ τ h.1 hs hA, (hs 72 (by decide) (by decide)).trans h.2⟩)
  exact (HT.seq hO1 a1 (HT.seq hO1 a2 (HT.seq hO1 a3 a4))).post fun τ h => ⟨h.1.1, h.1.2, h.2⟩

end HL

end RM

end RegularSampling
