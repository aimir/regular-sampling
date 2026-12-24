/-
  [IM] Appendix B, condition (ii) of `MishaMagic` ⇒ Assumption `assumeoutside` (b): the base point `w` of a tile has
  `Σ_{j ∈ J} w_j² ≤ 2 cap` (Correction 8 of `notes/im_explicit.md`, the lattice wrap).
  The point `x′ = τ_B(w + y)` supplied by (ii) has `Σ_{|x′_j| > r} x′_j² ≤ cap`. Here `x′ = w + y − M k` with `k ∈ {−1, 0, 1}^n`.
  Every wrapped coordinate (`k_i ≠ 0`) has `|x′_i| ≥ 1/(4κ)`, so there are at most `16κ² cap` of them, and on `J` the
  shift `M k` moves `w` by at most `2κδ + 2·off + κ|W|/n ≪ |x′_j|`.
  Unlike [IM]'s argument this does not use the S-property: `cap ≤ nρ/(4320κ⁵)` is enough.
-/
import RegularSampling.Analysis.IMProof.Misha

namespace RegularSampling.IM

namespace MishaAux

open Finset Matrix

variable {n : ℕ}

/-! ### Row and column sums under (M_property) -/

theorem row_abs_sum_le {A : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hd : ∀ j, |A j j| ≤ κ)
    (ho : ∀ j k, j ≠ k → |A j k| ≤ κ / n) (i : Fin n) : ∑ k, |A i k| ≤ 2 * κ := by
  have hn : (n : ℝ) ≠ 0 := by have := i.pos; exact_mod_cast this.ne'
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  have h1 : ∑ k ∈ univ.erase i, |A i k| ≤ κ :=
    calc ∑ k ∈ univ.erase i, |A i k| ≤ ∑ k ∈ univ.erase i, κ / n :=
          sum_le_sum fun k hk => ho i k (ne_of_mem_erase hk).symm
      _ ≤ ∑ k : Fin n, κ / n :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => by positivity
      _ = κ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  linarith [hd i]

theorem col_abs_sum_le {A : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (hd : ∀ j, |A j j| ≤ κ)
    (ho : ∀ j k, j ≠ k → |A j k| ≤ κ / n) (k : Fin n) : ∑ i, |A i k| ≤ 2 * κ := by
  have := row_abs_sum_le (A := A.transpose) hκ (fun j => hd j) (fun j l hjl => ho l j hjl.symm) k
  simpa using this

theorem abs_mulVec_le (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (i : Fin n) :
    |(A *ᵥ v) i| ≤ ∑ k, |A i k| * |v k| := by
  unfold mulVec dotProduct
  exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))

theorem mulVec_inf_le {A : Matrix (Fin n) (Fin n) ℝ} {R : ℝ} (hrow : ∀ i, ∑ k, |A i k| ≤ R) {v : Fin n → ℝ}
    {c : ℝ} (hv : ∀ k, |v k| ≤ c) (i : Fin n) : |(A *ᵥ v) i| ≤ R * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hv i)
  calc |(A *ᵥ v) i| ≤ ∑ k, |A i k| * |v k| := abs_mulVec_le A v i
    _ ≤ ∑ k, |A i k| * c := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hv k) (abs_nonneg _)
    _ = (∑ k, |A i k|) * c := by rw [sum_mul]
    _ ≤ R * c := mul_le_mul_of_nonneg_right (hrow i) hc

theorem mulVec_l1_le {A : Matrix (Fin n) (Fin n) ℝ} {R : ℝ} (hcol : ∀ k, ∑ i, |A i k| ≤ R) (v : Fin n → ℝ) :
    ∑ i, |(A *ᵥ v) i| ≤ R * ∑ k, |v k| := by
  calc ∑ i, |(A *ᵥ v) i| ≤ ∑ i, ∑ k, |A i k| * |v k| := sum_le_sum fun i _ => abs_mulVec_le A v i
    _ = ∑ k, (∑ i, |A i k|) * |v k| := by rw [sum_comm]; simp_rw [sum_mul]
    _ ≤ ∑ k, R * |v k| := sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hcol k) (abs_nonneg _)
    _ = R * ∑ k, |v k| := by rw [mul_sum]

theorem mulVec_split (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (j : Fin n) :
    (A *ᵥ v) j = A j j * v j + ∑ i ∈ univ.erase j, A j i * v i := by
  unfold mulVec dotProduct
  rw [← Finset.add_sum_erase _ _ (mem_univ j)]

theorem off_sum_le {A : Matrix (Fin n) (Fin n) ℝ} {κ : ℝ} (hκ : 0 ≤ κ) (ho : ∀ j k, j ≠ k → |A j k| ≤ κ / n)
    (v : Fin n → ℝ) (j : Fin n) : |∑ i ∈ univ.erase j, A j i * v i| ≤ κ / n * ∑ i, |v i| := by
  calc |∑ i ∈ univ.erase j, A j i * v i| ≤ ∑ i ∈ univ.erase j, |A j i| * |v i| :=
        (abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
    _ ≤ ∑ i ∈ univ.erase j, κ / n * |v i| :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (ho j i (ne_of_mem_erase hi).symm) (abs_nonneg _)
    _ ≤ ∑ i, κ / n * |v i| :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => mul_nonneg (by positivity) (abs_nonneg _)
    _ = κ / n * ∑ i, |v i| := by rw [mul_sum]

/-! ### Scalar facts -/

/-- The wrap of one coordinate: `k = ⌈t − ½⌉ ∈ {−1, 0, 1}`, `|t − k| ≤ ½`, and a wrapped coordinate has
`|t − k| ≥ ½ − δ` and `|t| ≤ |t − k| + 2δ`, when `t` is within `δ ≤ 1/60` of `s ∈ (−½, ½]`. -/
theorem ceil_shift {t s δ : ℝ} (hs1 : -(1 / 2) < s) (hs2 : s ≤ 1 / 2) (hts : |t - s| ≤ δ) (hδ : δ ≤ 1 / 60) :
    |((⌈t - 1 / 2⌉ : ℤ) : ℝ)| ≤ 1 ∧ |t - ((⌈t - 1 / 2⌉ : ℤ) : ℝ)| ≤ 1 / 2 ∧
      (((⌈t - 1 / 2⌉ : ℤ) : ℝ) ≠ 0 →
        1 / 2 - δ ≤ |t - ((⌈t - 1 / 2⌉ : ℤ) : ℝ)| ∧ |t| ≤ |t - ((⌈t - 1 / 2⌉ : ℤ) : ℝ)| + 2 * δ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hts
  have hu : ⌈t - 1 / 2⌉ ≤ 1 := Int.ceil_le.2 (by push_cast; linarith)
  have hl : -1 ≤ ⌈t - 1 / 2⌉ := Int.le_ceil_iff.2 (by push_cast; linarith)
  have hu' : ((⌈t - 1 / 2⌉ : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hu
  have hl' : (-1 : ℝ) ≤ ((⌈t - 1 / 2⌉ : ℤ) : ℝ) := by exact_mod_cast hl
  have c1 := Int.le_ceil (t - 1 / 2)
  have c2 := Int.ceil_lt_add_one (t - 1 / 2)
  refine ⟨abs_le.2 ⟨hl', hu'⟩, abs_le.2 ⟨by linarith, by linarith⟩, fun hne => ?_⟩
  have hne' : ⌈t - 1 / 2⌉ ≠ 0 := by intro h; apply hne; rw [h]; simp
  rcases (show ⌈t - 1 / 2⌉ = 1 ∨ ⌈t - 1 / 2⌉ = -1 by omega) with hk | hk
  · have hpos : 0 < t - 1 / 2 := Int.ceil_pos.1 (by rw [hk]; norm_num)
    rw [hk]; push_cast
    rw [abs_of_neg (by linarith), abs_of_pos (by linarith)]
    constructor <;> linarith
  · have hneg : t - 1 / 2 ≤ -1 := by
      have := Int.ceil_le.1 (le_of_eq hk); push_cast at this; linarith
    rw [hk]; push_cast
    rw [abs_of_pos (by linarith), abs_of_neg (by linarith)]
    constructor <;> linarith

theorem abs_le_add_sq_div {r : ℝ} (hr : 0 < r) (z : ℝ) : |z| ≤ r + (if r < |z| then z ^ 2 else 0) / r := by
  split_ifs with h
  · have h1 : |z| * r ≤ z ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
    have h2 : |z| ≤ z ^ 2 / r := by rw [le_div_iff₀ hr]; exact h1
    linarith
  · push Not at h; simp; linarith

/-- The numerical conditions of `tile_sum_core`. -/
theorem tile_numerics {κ ρ cap n : ℝ} (hκ : 1 ≤ κ) (hn : 1 ≤ n) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / (280 * κ ^ 3)) (hcap : cap ≤ n * ρ / (4320 * κ ^ 5)) :
    14 * κ * ρ / 3 ≤ 1 / 60 ∧ 2 * κ * (14 * κ * ρ / 3) ≤ 1 / (30 * κ) ∧ ρ / (18 * κ ^ 2) < 1 / (4 * κ) ∧
      κ / n * (2 * κ * (n * (ρ / (18 * κ ^ 2)) + cap / (ρ / (18 * κ ^ 2)))) ≤ 1 / (60 * κ) ∧
      (∀ Wc : ℝ, Wc * (1 / (4 * κ)) ^ 2 ≤ cap → κ / n * Wc ≤ ρ / (18 * κ ^ 2) / 15) ∧
      ρ / (18 * κ ^ 2) / 15 ≤ 1 / (30 * κ) := by
  have hκ0 : 0 < κ := by linarith
  have hn0 : 0 < n := by linarith
  have hκ2 : 1 ≤ κ ^ 2 := one_le_pow₀ hκ
  have hκ3 : 1 ≤ κ ^ 3 := one_le_pow₀ hκ
  have hρκ : ρ * (280 * κ ^ 3) ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hρ; linarith
  have hcapκ : cap * (4320 * κ ^ 5) ≤ n * ρ := by rw [le_div_iff₀ (by positivity)] at hcap; linarith
  have hρ1 : ρ ≤ 1 / 280 := by
    have : ρ * 280 ≤ ρ * (280 * κ ^ 3) := mul_le_mul_of_nonneg_left (by linarith) hρ0.le
    linarith
  have hρκ1 : ρ * κ ≤ 1 / 280 := by
    have : ρ * κ * 280 ≤ ρ * (280 * κ ^ 3) := by
      have : κ ≤ κ ^ 3 := by nlinarith
      nlinarith
    linarith
  have hρκ2 : ρ * κ ^ 2 ≤ 1 / 280 := by
    have : ρ * κ ^ 2 * 280 ≤ ρ * (280 * κ ^ 3) := by
      have : κ ^ 2 ≤ κ ^ 3 := by nlinarith
      nlinarith
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · rw [le_div_iff₀ (by positivity)]
    have : 2 * κ * (14 * κ * ρ / 3) * (30 * κ) = 280 * (ρ * κ ^ 3) := by ring
    rw [this]; linarith
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have e1 : κ / n * (2 * κ * (n * (ρ / (18 * κ ^ 2)) + cap / (ρ / (18 * κ ^ 2)))) =
        ρ / 9 + 36 * κ ^ 4 * cap / (n * ρ) := by field_simp; ring
    have b1 : ρ / 9 ≤ 1 / (120 * κ) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have b2 : 36 * κ ^ 4 * cap / (n * ρ) ≤ 1 / (120 * κ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 36 * κ ^ 4 * cap * (120 * κ) = cap * (4320 * κ ^ 5) := by ring
      rw [this]; linarith
    have e2 : 1 / (120 * κ) + 1 / (120 * κ) = 1 / (60 * κ) := by field_simp; norm_num
    rw [e1]; linarith
  · intro Wc hW
    have e : (1 / (4 * κ)) ^ 2 = 1 / (16 * κ ^ 2) := by field_simp; ring
    rw [e, mul_one_div, div_le_iff₀ (by positivity)] at hW
    rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
    have h2 : ρ / (18 * κ ^ 2) / 15 * n = n * ρ / (270 * κ ^ 2) := by field_simp; ring
    rw [h2, le_div_iff₀ (by positivity)]
    have h1 : κ * Wc ≤ κ * (cap * (16 * κ ^ 2)) := mul_le_mul_of_nonneg_left hW hκ0.le
    have : κ * (cap * (16 * κ ^ 2)) * (270 * κ ^ 2) = cap * (4320 * κ ^ 5) := by ring
    nlinarith
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-! ### The tile bound -/

/-- **Tiles have small base points** (Correction 8): under (M_property) with `ρ ≤ 1/(280κ³)` and
`cap ≤ nρ/(4320κ⁵)`, if every point of `B − B_abs` has `Σ_{|z_j| > ρ/(18κ²)} z_j² ≤ cap`, then every tile has
`Σ_{j ∈ J} w_j² ≤ 2 cap`. -/
theorem tile_sum_core {κ : ℝ} (hκ : 1 ≤ κ) {M : Matrix (Fin n) (Fin n) ℝ} (hM : MProp κ M) {ρ cap : ℝ}
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / (280 * κ ^ 3)) (hcap0 : 0 ≤ cap) (hcap : cap ≤ n * ρ / (4320 * κ ^ 5))
    {Babs : Set (Fin n → ℝ)}
    (hB : ∀ z ∈ cellB M \ Babs, ∑ j, (if ρ / (18 * κ ^ 2) < |z j| then z j ^ 2 else 0) ≤ cap)
    {J : Finset (Fin n)} {lo hi w : Fin n → ℝ} (hT : Tile M ρ Babs J lo hi w) :
    ∑ j ∈ J, w j ^ 2 ≤ 2 * cap := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp; linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast j₀.pos
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hδ60, h2κδ, hr4, hoff, hηW, hr15⟩ := tile_numerics hκ hn1 hρ0 hρ hcap
  obtain ⟨-, ⟨x, hx, hwx⟩, -, hbig, ⟨y, hy, hhit⟩⟩ := hT
  have hκ0 : 0 < κ := by linarith
  set r := ρ / (18 * κ ^ 2) with hr
  set δ := 14 * κ * ρ / 3 with hδ
  have hr0 : 0 < r := by rw [hr]; positivity
  -- (M_property)
  have hdI : ∀ j, |M⁻¹ j j| ≤ κ := fun j => abs_le.2 ⟨by linarith [(hM.diagInv j).1, inv_pos.2 hκ0],
    (hM.diagInv j).2⟩
  have hrowI := row_abs_sum_le (A := M⁻¹) hκ0.le hdI hM.offInv
  have hcolI := col_abs_sum_le (A := M⁻¹) hκ0.le hdI hM.offInv
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.2 hM.det_ne
  have hMinv : M * M⁻¹ = 1 := mul_nonsing_inv M hunit
  have hMinv' : M⁻¹ * M = 1 := nonsing_inv_mul M hunit
  -- coordinates
  obtain ⟨t, ht⟩ : ∃ t, t = M⁻¹ *ᵥ (w + y) := ⟨_, rfl⟩
  obtain ⟨kr, hkr⟩ : ∃ kr : Fin n → ℝ, kr = fun j => ((⌈t j - 1 / 2⌉ : ℤ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t' : Fin n → ℝ, t' = t - kr := ⟨_, rfl⟩
  obtain ⟨x', hx'def⟩ : ∃ x', x' = wrapB M (w + y) := ⟨_, rfl⟩
  have hx' : x' = M *ᵥ t' := by subst hx'def ht' hkr ht; rfl
  have hMt : M *ᵥ t = w + y := by rw [ht, mulVec_mulVec, hMinv, one_mulVec]
  have ht'x : M⁻¹ *ᵥ x' = t' := by rw [hx', mulVec_mulVec, hMinv', one_mulVec]
  have hsq := hB x' (hx'def ▸ hhit)
  -- `t` is within `δ` of the cell; the wrap of each coordinate
  have hts : ∀ j, |t j - (M⁻¹ *ᵥ x) j| ≤ δ := by
    intro j
    have e : t j - (M⁻¹ *ᵥ x) j = (M⁻¹ *ᵥ (w + y - x)) j := by rw [ht, mulVec_sub]; rfl
    rw [e]
    have hv : ∀ k, |(w + y - x) k| ≤ 7 * ρ / 3 := by
      intro k
      have h1 := hwx k
      have h2 : |y k| ≤ 2 * ρ := hy.1 k
      simp only [Pi.sub_apply, Pi.add_apply]
      calc |w k + y k - x k| = |(w k - x k) + y k| := by ring_nf
        _ ≤ |w k - x k| + |y k| := abs_add_le _ _
        _ ≤ 7 * ρ / 3 := by linarith
    have := mulVec_inf_le hrowI hv j
    rw [hδ]; linarith
  have hcs : ∀ j, |kr j| ≤ 1 ∧ |t' j| ≤ 1 / 2 ∧ (kr j ≠ 0 → 1 / 2 - δ ≤ |t' j| ∧ |t j| ≤ |t' j| + 2 * δ) := by
    intro j
    have := ceil_shift (hx j).1 (hx j).2 (hts j) hδ60
    rw [ht', hkr]; exact this
  -- `Σ |x′_j| ≤ n r + cap / r`
  obtain ⟨q, hq⟩ : ∃ q : Fin n → ℝ, q = fun j => if r < |x' j| then x' j ^ 2 else 0 := ⟨_, rfl⟩
  have hq0 : ∀ j, 0 ≤ q j := fun j => by rw [hq]; dsimp only; split_ifs <;> positivity
  have hsq' : ∑ j, q j ≤ cap := by rw [hq]; exact hsq
  have hS1 : ∑ j, |x' j| ≤ n * r + cap / r := by
    calc ∑ j, |x' j| ≤ ∑ j, (r + q j / r) :=
          sum_le_sum fun j _ => by rw [hq]; exact abs_le_add_sq_div hr0 (x' j)
      _ = n * r + (∑ j, q j) / r := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_div]
      _ ≤ n * r + cap / r := by gcongr
  have hT1 : ∑ j, |t' j| ≤ 2 * κ * (n * r + cap / r) := by
    rw [← ht'x]
    exact (mulVec_l1_le hcolI x').trans (mul_le_mul_of_nonneg_left hS1 (by positivity))
  obtain ⟨off, hoffdef⟩ : ∃ off, off = κ / n * (2 * κ * (n * r + cap / r)) := ⟨_, rfl⟩
  rw [← hoffdef] at hoff
  have hoffj : ∀ j, |∑ i ∈ univ.erase j, M j i * t' i| ≤ off := fun j => by
    rw [hoffdef]; exact (off_sum_le hκ0.le hM.off t' j).trans (mul_le_mul_of_nonneg_left hT1 (by positivity))
  have hx1 : ∀ j, M j j * |t' j| - off ≤ |x' j| := by
    intro j
    have hMjj0 : 0 < M j j := lt_of_lt_of_le (inv_pos.2 hκ0) (hM.diag j).1
    have hsplit : x' j = M j j * t' j + ∑ i ∈ univ.erase j, M j i * t' i := by rw [hx', mulVec_split]
    have h3 := abs_sub_abs_le_abs_sub (M j j * t' j) (-(∑ i ∈ univ.erase j, M j i * t' i))
    rw [abs_neg, sub_neg_eq_add, ← hsplit, abs_mul, abs_of_pos hMjj0] at h3
    linarith [hoffj j]
  -- wrapped coordinates are large, so there are few of them
  have hWbig : ∀ j, kr j ≠ 0 → 1 / (4 * κ) ≤ |x' j| := by
    intro j hj
    obtain ⟨-, -, hw⟩ := hcs j
    obtain ⟨h1, -⟩ := hw hj
    have hMjj : κ⁻¹ ≤ M j j := (hM.diag j).1
    have hMjj0 : 0 < M j j := lt_of_lt_of_le (inv_pos.2 hκ0) hMjj
    have ha : κ⁻¹ * (1 / 2 - δ) ≤ M j j * |t' j| := mul_le_mul hMjj h1 (by linarith) hMjj0.le
    have hc := hx1 j
    have e1 : 1 / (4 * κ) = κ⁻¹ * (1 / 4) := by field_simp
    have e2 : 1 / (60 * κ) = κ⁻¹ * (1 / 60) := by field_simp
    rw [e2] at hoff
    rw [e1]
    have h4 : κ⁻¹ * (1 / 4) ≤ κ⁻¹ * (1 / 2 - δ) - κ⁻¹ * (1 / 60) := by
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 hκ0).le
    linarith
  obtain ⟨W, hW⟩ : ∃ W : Finset (Fin n), W = univ.filter fun j => kr j ≠ 0 := ⟨_, rfl⟩
  have hWcard : (W.card : ℝ) * (1 / (4 * κ)) ^ 2 ≤ cap := by
    calc (W.card : ℝ) * (1 / (4 * κ)) ^ 2 = ∑ j ∈ W, (1 / (4 * κ)) ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ W, q j := sum_le_sum fun j hj => by
          have hb := hWbig j (by rw [hW] at hj; exact (mem_filter.1 hj).2)
          have hq' : q j = x' j ^ 2 := by rw [hq]; dsimp only; rw [if_pos (lt_of_lt_of_le hr4 hb)]
          rw [hq']
          have := pow_le_pow_left₀ (by positivity) hb 2
          rwa [sq_abs] at this
      _ ≤ ∑ j, q j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hq0 j
      _ ≤ cap := hsq'
  obtain ⟨η, hηdef⟩ : ∃ η, η = κ / n * W.card := ⟨_, rfl⟩
  have hη : η ≤ r / 15 := by rw [hηdef]; exact hηW _ hWcard
  have hMk : ∀ j, |∑ i ∈ univ.erase j, M j i * kr i| ≤ η := by
    intro j
    calc |∑ i ∈ univ.erase j, M j i * kr i| ≤ ∑ i ∈ univ.erase j, |M j i| * |kr i| :=
          (abs_sum_le_sum_abs _ _).trans (le_of_eq (by simp [abs_mul]))
      _ ≤ ∑ i ∈ univ.erase j, (if kr i ≠ 0 then κ / n else 0) := sum_le_sum fun i hi => by
          split_ifs with h
          · have hoff' := hM.off j i (ne_of_mem_erase hi).symm
            have hk' := (hcs i).1
            calc |M j i| * |kr i| ≤ κ / n * 1 := mul_le_mul hoff' hk' (abs_nonneg _) (by positivity)
              _ = κ / n := mul_one _
          · push Not at h; simp [h]
      _ ≤ ∑ i, (if kr i ≠ 0 then κ / n else 0) :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => by split_ifs <;> positivity
      _ = η := by rw [← sum_filter, sum_const, nsmul_eq_mul, hηdef, ← hW]; ring
  -- on `J`
  have key : ∀ j ∈ J, r < |x' j| ∧ |w j| ≤ 7 / 5 * |x' j| := by
    intro j hj
    have hyJ : y j = 0 := hy.2 j hj
    have hwJ : w j = (M *ᵥ t) j := by rw [hMt]; simp [hyJ]
    have hxJ : x' j = w j - (M *ᵥ kr) j := by
      rw [hx', ht', mulVec_sub, hMt]; simp [hyJ]
    have hbig2 : 2 * r < |w j| := by
      refine lt_of_le_of_lt ?_ (hbig j hj)
      have : Nonempty (Fin n) := ⟨j⟩
      have hsup : (⨆ i, M i i) ≤ κ := ciSup_le fun i => (hM.diag i).2
      have hsup0 : 0 < ⨆ i, M i i := lt_of_lt_of_le (lt_of_lt_of_le (inv_pos.2 hκ0) (hM.diag j).1)
        (le_ciSup (f := fun i => M i i) (Set.finite_range _).bddAbove j)
      have hMjj : κ⁻¹ ≤ M j j := (hM.diag j).1
      rw [le_div_iff₀ (by positivity)]
      have h1 : 2 * r * (9 * ⨆ i, M i i) ≤ 2 * r * (9 * κ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : 2 * r * (9 * κ) = ρ * κ⁻¹ := by rw [hr]; field_simp; ring
      have h3 : ρ * κ⁻¹ ≤ ρ * M j j := mul_le_mul_of_nonneg_left hMjj hρ0.le
      linarith
    obtain ⟨-, -, hkW⟩ := hcs j
    by_cases hk : kr j = 0
    · have hMkj : |(M *ᵥ kr) j| ≤ η := by rw [mulVec_split, hk, mul_zero, zero_add]; exact hMk j
      have h1 : |w j - x' j| ≤ η := by rw [hxJ]; simpa using hMkj
      have h2 := abs_sub_abs_le_abs_sub (w j) (x' j)
      have hx'r : r < |x' j| := by linarith
      exact ⟨hx'r, by linarith⟩
    · have hb := hWbig j hk
      obtain ⟨-, h2⟩ := hkW hk
      have hMjj0 : 0 < M j j := lt_of_lt_of_le (inv_pos.2 hκ0) (hM.diag j).1
      have hMjjκ : M j j ≤ κ := (hM.diag j).2
      have hw1 : |w j| ≤ M j j * |t j| + off + η := by
        rw [hwJ, mulVec_split]
        have e : ∑ i ∈ univ.erase j, M j i * t i =
            ∑ i ∈ univ.erase j, M j i * t' i + ∑ i ∈ univ.erase j, M j i * kr i := by
          rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_; rw [ht']; simp only [Pi.sub_apply]; ring
        rw [e]
        calc |M j j * t j + (∑ i ∈ univ.erase j, M j i * t' i + ∑ i ∈ univ.erase j, M j i * kr i)| ≤
              |M j j * t j| + (|∑ i ∈ univ.erase j, M j i * t' i| + |∑ i ∈ univ.erase j, M j i * kr i|) :=
            (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
          _ ≤ M j j * |t j| + (off + η) := by
            rw [abs_mul, abs_of_pos hMjj0]; exact add_le_add le_rfl (add_le_add (hoffj j) (hMk j))
          _ = _ := by ring
      have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
      have hΔ : M j j * (2 * δ) ≤ 1 / (30 * κ) := by
        have : M j j * (2 * δ) ≤ κ * (2 * δ) := mul_le_mul_of_nonneg_right hMjjκ (by positivity)
        linarith
      have hη' : η ≤ 1 / (30 * κ) := le_trans hη hr15
      have hsum : M j j * (2 * δ) + 2 * off + η ≤ 2 / 5 * (1 / (4 * κ)) := by
        have e : 2 / 5 * (1 / (4 * κ)) = 1 / (30 * κ) + 2 * (1 / (60 * κ)) + 1 / (30 * κ) := by
          field_simp; norm_num
        rw [e]; linarith
      have hw2 : |w j| ≤ |x' j| + (M j j * (2 * δ) + 2 * off + η) := by
        have h5 := mul_le_mul_of_nonneg_left h2 hMjj0.le
        rw [mul_add] at h5
        linarith [hx1 j]
      refine ⟨lt_of_lt_of_le hr4 hb, ?_⟩
      have : 2 / 5 * (1 / (4 * κ)) ≤ 2 / 5 * |x' j| := mul_le_mul_of_nonneg_left hb (by norm_num)
      linarith
  -- the sum
  calc ∑ j ∈ J, w j ^ 2 ≤ ∑ j ∈ J, 49 / 25 * q j := sum_le_sum fun j hj => by
        obtain ⟨h1, h2⟩ := key j hj
        have hq' : q j = x' j ^ 2 := by rw [hq]; dsimp only; rw [if_pos h1]
        rw [hq']
        have h3 : |w j| ^ 2 ≤ (7 / 5 * |x' j|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
        rw [sq_abs, mul_pow, sq_abs] at h3
        norm_num at h3 ⊢
        linarith
    _ = 49 / 25 * ∑ j ∈ J, q j := by rw [mul_sum]
    _ ≤ 49 / 25 * ∑ j, q j :=
        mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hq0 j) (by norm_num)
    _ ≤ 49 / 25 * cap := by gcongr
    _ ≤ 2 * cap := by linarith

end MishaAux

end RegularSampling.IM
