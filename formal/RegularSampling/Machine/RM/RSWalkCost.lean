/-
  M5, random LOOP components: the cost of one step of Huber's walk with its loop test.

  The step (base coin, read, geometric draw, branch) and the loop test are paid by the inflated declared costs of
  the base coin and of the geometric draw (`Rand.inflate (walkA sz kn kd)`): the base coin's constant grows with the
  ambient size as `(b₀+1)^cb·2^cb`, and the deterministic parts, the geometric draw and the test are bounded by
  `KR·poly(msz σin)` times the inflated geometric cost, using `E[(size g + 1)^53] ≤ 1 + 2^53·halfSum 53` for the
  geometric law with bias at least `1/2` (`C ≥ 2`).
-/
import RegularSampling.Machine.RM.RSHuberWalk

namespace RegularSampling
namespace RM
open scoped ENNReal
open RegularSampling.Rand
noncomputable section
namespace Comp

/-! ### Size bounds -/

theorem msz_append_le {m n : ℕ} (h : Fin m → ℕ) (σ : Fin n → ℕ) : msz (Fin.append h σ) ≤ max (msz h) (msz σ) := by
  refine msz_le_of _ _ fun j => ?_
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [Fin.append_left]; exact (size_le_msz h i).trans (le_max_left _ _)
  · simp only [Fin.append_right]; exact (size_le_msz σ i).trans (le_max_right _ _)

variable {ab : ℕ}

theorem mszOut_bvv_le (h : Fin 22 → ℕ) (σ : Fin ab → ℕ) : mszOut (bvv ab) (Fin.append h σ) ≤ msz h := by
  unfold mszOut
  refine Finset.sup_le fun j _ => ?_
  split_ifs with hj
  · exact Nat.zero_le _
  · refine Fin.addCases (motive := fun j => ¬ (∃ i, bvv ab i = j) → Nat.size (Fin.append h σ j) ≤ msz h)
      (fun i _ => ?_) (fun i hi => absurd ⟨i, rfl⟩ hi) j hj
    simp only [Fin.append_left]; exact size_le_msz h i

theorem msz_hs_le (Cn Cd kn kd g i hB hG fl res tmp M : ℕ) (h1 : Nat.size Cn ≤ M) (h2 : Nat.size Cd ≤ M)
    (h3 : Nat.size kn ≤ M) (h4 : Nat.size kd ≤ M) (h5 : Nat.size g ≤ M) (h6 : Nat.size i ≤ M)
    (h7 : Nat.size hB ≤ M) (h8 : Nat.size hG ≤ M) (h9 : Nat.size fl ≤ M) (h10 : Nat.size res ≤ M)
    (h11 : Nat.size tmp ≤ M) : msz (hs Cn Cd kn kd g i hB hG fl res tmp) ≤ M := by
  have h0 : Nat.size (Cn - Cd) ≤ M := (Nat.size_le_size (Nat.sub_le _ _)).trans h1
  refine msz_le_of _ _ fun j => ?_
  fin_cases j <;> simp [hs] <;> assumption

/-- Expected size powers of a geometric draw with bias `≥ 1/2`. -/
theorem tsum_geom_size (a : ℚ) (h0 : 1 / 2 ≤ a) (h1 : a ≤ 1) (A : ℕ) :
    ∑' g, (geometric a).dist g * (((Nat.size g + A) ^ 53 : ℕ) : ℝ≥0∞) ≤
      ((A ^ 53 : ℕ) : ℝ≥0∞) + (((A + 1) ^ 53 : ℕ) : ℝ≥0∞) * halfSum 53 := by
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  refine add_le_add ?_ ?_
  · rw [Nat.size_zero, zero_add]
    calc (geometric a).dist 0 * ((A ^ 53 : ℕ) : ℝ≥0∞) ≤ 1 * ((A ^ 53 : ℕ) : ℝ≥0∞) := by
          gcongr; exact dist_le_one _ _
      _ = _ := one_mul _
  · rw [halfSum, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun t => ?_
    have hs : Nat.size (t + 1) ≤ t + 1 := Nat.size_le.2 (Nat.lt_two_pow_self)
    have hp : (Nat.size (t + 1) + A) ^ 53 ≤ (A + 1) ^ 53 * (t + 1) ^ 53 := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by nlinarith) 53
    calc (geometric a).dist (t + 1) * (((Nat.size (t + 1) + A) ^ 53 : ℕ) : ℝ≥0∞)
        ≤ (2⁻¹ : ℝ≥0∞) ^ t * (((A + 1) ^ 53 * (t + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
          have hp' : (((Nat.size (t + 1) + A) ^ 53 : ℕ) : ℝ≥0∞) ≤ (((A + 1) ^ 53 * (t + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
            exact_mod_cast hp
          exact mul_le_mul' (geometric_succ_le_half a h0 h1 t) hp'
      _ = (((A + 1) ^ 53 : ℕ) : ℝ≥0∞) * ((2⁻¹ : ℝ≥0∞) ^ t * (((t + 1 : ℕ) : ℝ≥0∞) ^ 53)) := by
          push_cast; ring

theorem walkPost_straight : walkPost.Straight := by
  simp [walkPost, wp1, wp2, wp3, wp4, LS.Straight]

theorem walkPost_bm (M : ℕ) : walkPost.bm M ≤ 2 * M + 6 := by
  simp only [walkPost, wp1, wp2, wp3, wp4, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, Nat.size_zero, Nat.size_one]
  omega

theorem walkPost_steps (σ : Fin 22 → ℕ) : walkPost.steps σ ≤ 80 := by
  simp only [walkPost, wp1, wp2, wp3, wp4, LS.steps, LE.steps]
  split_ifs <;> simp [LS.steps, LE.steps] <;> split_ifs <;> simp [LS.steps, LE.steps]

theorem readB_straight (o : Fin ab) : (readB o).Straight := by simp [readB, LS.Straight]

theorem readB_bm (o : Fin ab) (M : ℕ) : (readB o).bm M ≤ M := by
  simp only [readB, LS.bm, LE.bm, Nat.size_zero]; omega

theorem readB_steps (o : Fin ab) (σ : Fin (22 + ab) → ℕ) : (readB o).steps σ ≤ 6 := by
  simp [readB, LS.steps, LE.steps]

theorem size_i_le {kn kd i : ℕ} (hi : (i : ℚ) < (kn : ℚ) / kd) : Nat.size i ≤ Nat.log2 ⌈(kn : ℚ) / kd⌉₊ + 1 := by
  have h1 : i < ⌈(kn : ℚ) / kd⌉₊ := Nat.lt_ceil.2 hi
  exact (Nat.size_le_size h1.le).trans (Nat.size_le.2 Nat.lt_log2_self)

/-- `x + y + z ≤ x y z` for `x, y, z ≥ 2`. -/
theorem add3_le_mul3 {x y z : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hz : 2 ≤ z) : x + y + z ≤ x * y * z := by
  have h1 : x + y ≤ x * y := by nlinarith
  have h2 : 2 ≤ x * y := by nlinarith
  nlinarith

/-- The inflation size of the walk: the phase size and `log₂ ⌈k⌉`. -/
def walkA (sz kn kd : ℕ) : ℕ := sz + Nat.log2 ⌈(kn : ℚ) / kd⌉₊

/-- The bound for opc on `W + 1`, split into the base data, the walk size and the geometric draw. -/
theorem opc_walk_le (k b₀ m A s : ℕ) :
    opc k (max b₀ (2 * (m + A + s + 4))) ≤
      KR k b₀ * ((2 * m + 5) ^ 53 * (2 ^ 53 * (A + 1) ^ 53) * (2 ^ 53 * (s + 1) ^ 53)) := by
  refine (opc_le_KR k b₀ _).trans (Nat.mul_le_mul_left _ ?_)
  have h := add3_le_mul3 (x := 2 * m + 5) (y := 2 * A + 2) (z := 2 * s + 2) (by omega) (by omega) (by omega)
  calc (2 * (m + A + s + 4) + 1) ^ 53 ≤ ((2 * m + 5) * (2 * A + 2) * (2 * s + 2)) ^ 53 :=
        Nat.pow_le_pow_left (by omega) _
    _ = (2 * m + 5) ^ 53 * (2 ^ 53 * (A + 1) ^ 53) * (2 ^ 53 * (s + 1) ^ 53) := by
        rw [mul_pow, mul_pow, show 2 * A + 2 = 2 * (A + 1) by ring, show 2 * s + 2 = 2 * (s + 1) by ring,
          mul_pow, mul_pow]


theorem mszOut_hv_le (h : Fin 22 → ℕ) (σ : Fin ab → ℕ) : mszOut (hv ab) (Fin.append h σ) ≤ msz σ := by
  unfold mszOut
  refine Finset.sup_le fun j _ => ?_
  split_ifs with hj
  · exact Nat.zero_le _
  · refine Fin.addCases (motive := fun j => ¬ (∃ i, hv ab i = j) → Nat.size (Fin.append h σ j) ≤ msz σ)
      (fun i hi => absurd ⟨i, rfl⟩ hi) (fun i _ => ?_) j hj
    simp only [Fin.append_right]; exact size_le_msz σ i

theorem msz_update_le' {n : ℕ} (σ : Fin n → ℕ) (o : Fin n) (x : ℕ) :
    msz (Function.update σ o x) ≤ max (msz σ) (Nat.size x) := by
  refine msz_le_of _ _ fun j => ?_
  by_cases h : j = o
  · subst h; simp
  · rw [Function.update_of_ne h]; exact (size_le_msz σ j).trans (le_max_left _ _)

/-- The position of a walk outcome. -/
def walkPos : ℕ ⊕ Option ℕ → ℕ
  | .inl i => i
  | .inr none => 0
  | .inr (some i) => i

theorem walkPos_branch_le (k : ℚ) (i : ℕ) (B : Bool) (g : ℕ) : walkPos (walkBranch k i B g) ≤ i + g := by
  unfold walkBranch
  simp only []
  split_ifs <;> simp [walkPos] <;> (try split_ifs) <;> omega

theorem msz_walkEnc_le' (Cn Cd kn kd M : ℕ) (hM1 : Nat.size Cn ≤ M) (hM2 : Nat.size Cd ≤ M)
    (hM3 : Nat.size kn ≤ M) (hM4 : Nat.size kd ≤ M) (hM : 1 ≤ M) (y : ℕ ⊕ Option ℕ)
    (hy : Nat.size (walkPos y) ≤ M) : msz (walkEnc Cn Cd kn kd y) ≤ M := by
  rcases y with i | _ | i <;> simp only [walkEnc, walkH, walkPos] at hy ⊢ <;>
    refine msz_hs_le _ _ _ _ _ _ _ _ _ _ _ _ hM1 hM2 hM3 hM4 (by simp) (by simpa using hy) (by simp) (by simp)
      ?_ ?_ (by simp) <;> simp <;> omega

/-- The states after a walk step have at most `M + |g| + 1` bits. -/
theorem msz_walkEnc_le (Cn Cd kn kd i : ℕ) (B : Bool) (g M : ℕ) (k : ℚ) (hM1 : Nat.size Cn ≤ M)
    (hM2 : Nat.size Cd ≤ M) (hM3 : Nat.size kn ≤ M) (hM4 : Nat.size kd ≤ M) (hMi : Nat.size i ≤ M) :
    msz (walkEnc Cn Cd kn kd (walkBranch k i B g)) ≤ M + Nat.size g + 1 := by
  refine msz_walkEnc_le' _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) _ ?_
  refine (Nat.size_le_size (walkPos_branch_le k i B g)).trans (Nat.size_le.2 ?_)
  have a1 := Nat.lt_size_self i
  have a2 := Nat.lt_size_self g
  have b1 : 2 ^ Nat.size i ≤ 2 ^ (M + Nat.size g) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have b2 : 2 ^ Nat.size g ≤ 2 ^ (M + Nat.size g) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]; omega

/-- The geometric part's constant, before the base data factor. -/
def KWG : ℕ := 7 * 143 * 2 ^ 107 * 5 ^ 107 * 2 ^ 54

/-- **The cost of one walk step with its loop test**: paid by the inflated base coin and geometric draw. -/
theorem walkStep_cost (k b₀ : ℕ) (baseRS : RS ab) (o : Fin ab) (σin : Fin ab → ℕ) (ho : σin o = 0)
    (base : Rand Bool) (Kb : ℝ≥0∞) (cb e₁ : ℕ)
    (hbase : ∀ b, Impl (baseRS.den k b σin) base (fun B => Function.update σin o B.toNat)
      (Kb * (((b + 1) ^ cb : ℕ) : ℝ≥0∞)) e₁)
    (hb1 : 1 ≤ base.cost e₁)
    (Cn Cd kn kd : ℕ) (hkd : 0 < kd) (hCd : 0 < Cd) (hCC : Cd ≤ Cn) (hC2 : 2 * Cd ≤ Cn) (C : ℚ)
    (hC : (Cn : ℚ) / Cd = C) (hcop : Nat.Coprime Cn Cd) (sz : ℕ)
    (hS1 : Nat.size Cn ≤ sz + 1) (hS2 : Nat.size Cd ≤ sz + 1) (hS3 : Nat.size kn ≤ sz + 1) (hS4 : Nat.size kd ≤ sz + 1)
    (hc1 : Nat.size Cn + 1 ≤ 1 * (bitSize ((C - 1) / C) + 1))
    (i : ℕ) (hi : (i : ℚ) < (kn : ℚ) / kd) {e : ℕ} (he : cb + e₁ ≤ e) (he' : 160 ≤ e) :
    (Rand.bind ((walkStep baseRS o).den k b₀ (Fin.append (walkH Cn Cd kn kd i 1 0) σin)) fun σ' =>
        Rand.bind (Rand.work (condC k b₀ (.var (hv ab 18)) σ') 0) fun _ => Rand.pure σ').cost 0 ≤
      2 * Kb * ((((b₀ + 1) ^ cb * 2 ^ cb : ℕ)) : ℝ≥0∞) * (inflate (walkA sz kn kd) base).cost e +
      (KR k (max b₀ (msz σin)) : ℝ≥0∞) * ((KWG : ℝ≥0∞) + (((2 * msz σin + 5) ^ 53 * 2 ^ 106 : ℕ) : ℝ≥0∞) *
        (6 + 83 * (1 + 2 ^ 53 * halfSum 53))) *
        (inflate (walkA sz kn kd) (geometric ((C - 1) / C))).cost e := by
  classical
  set A := walkA sz kn kd with hA
  set m := msz σin with hm
  set b₁ := max b₀ m with hb₁
  set X := (inflate A base).cost e with hX
  set Y := (inflate A (geometric ((C - 1) / C))).cost e with hY
  set τ0 := Fin.append (walkH Cn Cd kn kd i 1 0) σin with hτ0
  have hCn : 0 < Cn := lt_of_lt_of_le hCd hCC
  have hq : (((Cn - Cd : ℕ) : ℚ) / Cn) = (C - 1) / C := by
    rw [← hC, Nat.cast_sub hCC]; field_simp
  have hsi : Nat.size i ≤ A + 1 := (size_i_le hi).trans (by simp only [hA, walkA]; omega)
  have hSA : Nat.size Cn ≤ A + 1 ∧ Nat.size Cd ≤ A + 1 ∧ Nat.size kn ≤ A + 1 ∧ Nat.size kd ≤ A + 1 := by
    simp only [hA, walkA]; omega
  obtain ⟨hA1, hA2, hA3, hA4⟩ := hSA
  -- the geometric draw pays `(A + 1)^53`
  have hg1 : ∀ e', 1 ≤ (geometric ((C - 1) / C)).cost e' := by
    intro e'
    refine le_trans ?_ (cost_iter_ge e' 1 (geomBody ((C - 1) / C)))
    rw [geomBody_cost]
    exact le_trans (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) le_self_add
  have hYA : (((A + 1) ^ 53 : ℕ) : ℝ≥0∞) * (geometric ((C - 1) / C)).cost 107 ≤ Y := by
    refine le_trans ?_ (cost_inflate_ge e 53 A (by omega) _)
    gcongr; exact cost_mono_exp (by omega) _
  have hYA' : (((A + 1) ^ 53 : ℕ) : ℝ≥0∞) ≤ Y :=
    le_trans (le_mul_of_one_le_right zero_le (hg1 107)) hYA
  have hXA : (((A + 1) ^ cb : ℕ) : ℝ≥0∞) * base.cost e₁ ≤ X := by
    refine le_trans ?_ (cost_inflate_ge e cb A (by omega) base)
    gcongr; exact cost_mono_exp (by omega) _
  -- the components
  have hb' : Impl (baseRS.den k (max b₀ (mszOut (bvv ab) τ0)) (τ0 ∘ bvv ab)) base
      (fun B => Function.update σin o B.toNat) (Kb * (((max b₀ (mszOut (bvv ab) τ0) + 1) ^ cb : ℕ) : ℝ≥0∞)) e₁ := by
    rw [hτ0, append_comp_bvv]; exact hbase _
  have hbR := Impl.rename (bvv_inj ab) k b₀ baseRS τ0 hb'
  have hgR : ∀ B : Bool, Impl ((geomRS.rename (hv ab ∘ fG)).den k b₀
      (Fin.append (hs Cn Cd kn kd 0 i B.toNat 0 1 0 0) σin)) (geometric ((C - 1) / C))
      (fun g => merge (hv ab ∘ fG) (Fin.append (hs Cn Cd kn kd 0 i B.toNat 0 1 0 0) σin) (geomOut (Cn - Cd) Cn g))
      (7 * KGeom k (max b₀ (mszOut (hv ab ∘ fG) (Fin.append (hs Cn Cd kn kd 0 i B.toNat 0 1 0 0) σin))) 1) 107 := by
    intro B
    refine Impl.rename ((hv_inj ab).comp fG_inj) k b₀ geomRS _ ?_
    rw [append_comp_hvfG, hs_comp_fG]
    exact geomRS_geometric k _ (Cn - Cd) Cn ((C - 1) / C) hCn (Nat.sub_le _ _) hq 1 hc1 le_rfl
  -- the bound per state: `W s` with `s` the size of the geometric draw
  set Q : ℕ → ℕ := fun s => KR k b₁ * ((2 * m + 5) ^ 53 * (2 ^ 53 * (A + 1) ^ 53) * (2 ^ 53 * (s + 1) ^ 53))
    with hQ
  have hopc : ∀ s W, W ≤ max b₀ (2 * (m + A + s + 4)) → opc k W ≤ Q s := by
    intro s W hW
    refine (opc_mono' hW).trans ((opc_walk_le k b₀ m A s).trans (Nat.mul_le_mul_right _ (KR_mono (le_max_left _ _))))
  -- the deterministic parts
  have hread : ∀ B : Bool, (readB o).steps (Fin.append (walkH Cn Cd kn kd i 1 0) (Function.update σin o B.toNat)) *
      opc k (bitsS b₀ (readB o) (Fin.append (walkH Cn Cd kn kd i 1 0) (Function.update σin o B.toNat))) ≤
      6 * Q 0 := by
    intro B
    refine Nat.mul_le_mul (readB_steps o _) (hopc 0 _ ?_)
    have hM : ∀ j, Nat.size (Fin.append (walkH Cn Cd kn kd i 1 0) (Function.update σin o B.toNat) j) ≤ m + A + 1 := by
      intro j
      refine (size_le_msz _ j).trans ((msz_append_le _ _).trans (max_le ?_ ?_))
      · exact (msz_hs_le _ _ _ _ _ _ _ _ _ _ _ (A + 1) hA1 hA2 hA3 hA4 (by simp) hsi (by simp) (by simp)
          (by simp) (by simp) (by simp)).trans (by omega)
      · refine (msz_update_le' _ _ _).trans (max_le (by omega) ?_)
        cases B <;> simp
    have h1 := bitsS_le_of_straight (b₀ := b₀) (readB o) (readB_straight o) _ hM
    have h2 := readB_bm o (m + A + 1)
    omega
  have hpost : ∀ (B : Bool) (g : ℕ), (walkPost.rename (hv ab)).steps (Fin.append (hs Cn Cd kn kd g i B.toNat 0 1 0 0) σin) *
      opc k (bitsS b₀ (walkPost.rename (hv ab)) (Fin.append (hs Cn Cd kn kd g i B.toNat 0 1 0 0) σin)) ≤
      80 * Q (Nat.size g) := by
    intro B g
    rw [LS.steps_rename (hv_inj ab), append_comp_hv]
    refine Nat.mul_le_mul (walkPost_steps _) (hopc _ _ ?_)
    refine (bitsS_rename (hv_inj ab) b₀ walkPost _).trans ?_
    rw [append_comp_hv]
    have hM : ∀ j, Nat.size (hs Cn Cd kn kd g i B.toNat 0 1 0 0 j) ≤ A + 1 + Nat.size g := fun j =>
      (size_le_msz _ j).trans (msz_hs_le _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by cases B <;> simp <;> omega) (by simp) (by simp; omega) (by simp) (by simp))
    have h1 := bitsS_le_of_straight (b₀ := max b₀ (mszOut (hv ab) (Fin.append (hs Cn Cd kn kd g i B.toNat 0 1 0 0) σin)))
      walkPost walkPost_straight _ hM
    have h2 := walkPost_bm (A + 1 + Nat.size g)
    have h3 := mszOut_hv_le (hs Cn Cd kn kd g i B.toNat 0 1 0 0) σin
    omega
  have htest : ∀ (B : Bool) (g : ℕ), condC k b₀ (.var (hv ab 18))
      (Fin.append (walkEnc Cn Cd kn kd (walkBranch ((kn : ℚ) / kd) i B g)) σin) ≤ 3 * Q (Nat.size g) := by
    intro B g
    unfold condC
    simp only [LE.steps]
    refine Nat.mul_le_mul_left 3 (hopc _ _ ?_)
    have h1 := msz_append_le (walkEnc Cn Cd kn kd (walkBranch ((kn : ℚ) / kd) i B g)) σin
    have h2 := msz_walkEnc_le Cn Cd kn kd i B g (A + 1) ((kn : ℚ) / kd) hA1 hA2 hA3 hA4 hsi
    simp only [bitsE, LE.mb]
    omega
  -- the geometric draw
  have hgeomB : ∀ B : Bool, ((geomRS.rename (hv ab ∘ fG)).den k b₀
      (Fin.append (hs Cn Cd kn kd 0 i B.toNat 0 1 0 0) σin)).cost 0 ≤ (KWG : ℝ≥0∞) * KR k b₁ * Y := by
    intro B
    refine (hgR B).2.trans ?_
    set b'' := max b₀ (mszOut (hv ab ∘ fG) (Fin.append (hs Cn Cd kn kd 0 i B.toNat 0 1 0 0) σin))
    have hb'' : b'' ≤ max b₁ (A + 1) := by
      have h1 := mszOut_le_msz (f := hv ab ∘ fG) (Fin.append (hs Cn Cd kn kd 0 i B.toNat 0 1 0 0) σin)
      have h2 := msz_append_le (hs Cn Cd kn kd 0 i B.toNat 0 1 0 0) σin
      have h3 := msz_hs_le Cn Cd kn kd 0 i B.toNat 0 1 0 0 (A + 1) hA1 hA2 hA3 hA4 (by simp) hsi
        (by cases B <;> simp) (by simp) (by simp) (by simp) (by simp)
      omega
    have hKR : KR k b'' ≤ KR k b₁ * (2 ^ 53 * (A + 1) ^ 53) := by
      refine (KR_mono hb'').trans ((KR_max_le k b₁ (A + 1)).trans (Nat.mul_le_mul_left _ ?_))
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) _
    have hN : 7 * KGeom k b'' 1 ≤ (7 * 143 * 2 ^ 107 * 5 ^ 107 * 2 ^ 53) * (KR k b₁ * (A + 1) ^ 53) := by
      unfold KGeom
      generalize KR k b'' = r at hKR
      generalize KR k b₁ = r₁ at hKR
      generalize (A + 1) ^ 53 = P at hKR
      norm_num at hKR ⊢
      nlinarith
    have hK : (KWG : ℝ≥0∞) = ((7 * 143 * 2 ^ 107 * 5 ^ 107 * 2 ^ 53 : ℕ) : ℝ≥0∞) * 2 := by
      unfold KWG; push_cast; ring
    have hc : (geometric ((C - 1) / C)).cost 107 + 1 ≤ 2 * (geometric ((C - 1) / C)).cost 107 := by
      rw [two_mul]; gcongr; exact hg1 107
    calc 7 * (KGeom k b'' 1 : ℝ≥0∞) * ((geometric ((C - 1) / C)).cost 107 + 1)
        ≤ (((7 * 143 * 2 ^ 107 * 5 ^ 107 * 2 ^ 53) * (KR k b₁ * (A + 1) ^ 53) : ℕ) : ℝ≥0∞) *
            (2 * (geometric ((C - 1) / C)).cost 107) := by
          gcongr
          exact_mod_cast hN
      _ = (KWG : ℝ≥0∞) * KR k b₁ * ((((A + 1) ^ 53 : ℕ) : ℝ≥0∞) * (geometric ((C - 1) / C)).cost 107) := by
          rw [hK]; push_cast; ring
      _ ≤ (KWG : ℝ≥0∞) * KR k b₁ * Y := by gcongr
  -- abbreviations for the parts
  let rd : Bool → ℕ := fun B => (readB o).steps (Fin.append (walkH Cn Cd kn kd i 1 0) (Function.update σin o B.toNat)) *
    opc k (bitsS b₀ (readB o) (Fin.append (walkH Cn Cd kn kd i 1 0) (Function.update σin o B.toNat)))
  let ps : Bool → ℕ → ℕ := fun B g => (walkPost.rename (hv ab)).steps (Fin.append (hs Cn Cd kn kd g i B.toNat 0 1 0 0) σin) *
    opc k (bitsS b₀ (walkPost.rename (hv ab)) (Fin.append (hs Cn Cd kn kd g i B.toNat 0 1 0 0) σin))
  let tc : Bool → ℕ → ℕ := fun B g =>
    condC k b₀ (.var (hv ab 18)) (Fin.append (walkEnc Cn Cd kn kd (walkBranch ((kn : ℚ) / kd) i B g)) σin)
  let gc : Bool → ℝ≥0∞ := fun B =>
    ((geomRS.rename (hv ab ∘ fG)).den k b₀ (Fin.append (hs Cn Cd kn kd 0 i B.toNat 0 1 0 0) σin)).cost 0
  -- the test, through the law of the step
  have etest : ∀ σ', (Rand.bind (Rand.work (condC k b₀ (.var (hv ab 18)) σ') 0) fun _ => Rand.pure σ').cost 0 =
      (condC k b₀ (.var (hv ab 18)) σ' : ℝ≥0∞) := by
    intro σ'; rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_pure]; simp
  have hTsum : ∑' σ', ((walkStep baseRS o).den k b₀ τ0).dist σ' * (condC k b₀ (.var (hv ab 18)) σ' : ℝ≥0∞) =
      ∑' B, base.dist B * ∑' g, (geometric ((C - 1) / C)).dist g * (tc B g : ℝ≥0∞) := by
    rw [walkStep_law k b₀ baseRS o σin ho base (fun b H => (hbase b).1 H) Cn Cd kn kd hkd hCd hCC C hC hcop sz i]
    rw [walkBody, tsum_work, tsum_bind]
    refine tsum_congr fun B => ?_
    rw [dist_inflate, tsum_bind]
    refine congrArg (HMul.hMul (base.dist B)) (tsum_congr fun g => ?_)
    rw [dist_inflate, tsum_rpure]
  -- the step, through the laws of its parts
  have hS : ((walkStep baseRS o).den k b₀ τ0).cost 0 = ((baseRS.rename (bvv ab)).den k b₀ τ0).cost 0 +
      ∑' B, base.dist B * ((rd B : ℝ≥0∞) + (gc B + ∑' g, (geometric ((C - 1) / C)).dist g * (ps B g : ℝ≥0∞))) := by
    rw [walkStep, RS.den, cost_bind, hbR.1 (fun σ1 => ((RS.seq (RS.det (readB o)) (RS.seq (geomRS.rename (hv ab ∘ fG))
      (RS.det (walkPost.rename (hv ab))))).den k b₀ σ1).cost 0)]
    refine congrArg (HAdd.hAdd _) (tsum_congr fun B => ?_)
    refine congrArg (HMul.hMul (base.dist B)) ?_
    simp only [hτ0, merge_bvv, rd, ps, gc]
    rw [RS.den, cost_bind, RS.cost_det, RS.den, tsum_work, tsum_rpure, exec_readB o Cn Cd kn kd i σin B ho, RS.den,
      cost_bind, (hgR B).1 (fun σ3 => ((RS.det (walkPost.rename (hv ab))).den k b₀ σ3).cost 0)]
    refine congrArg (HAdd.hAdd _) (congrArg (HAdd.hAdd _) (tsum_congr fun g => ?_))
    dsimp only
    rw [merge_hvfG, merge_walkG, RS.cost_det]
  -- `C ≥ 2`, so the geometric draw has bias at least `1/2`
  have hC2' : (2 : ℚ) ≤ C := by
    rw [← hC, le_div_iff₀ (by exact_mod_cast hCd)]; exact_mod_cast hC2
  have hq0 : (1 : ℚ) / 2 ≤ (C - 1) / C := by rw [le_div_iff₀ (by linarith)]; linarith
  have hq1 : (C - 1) / C ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  set HG : ℝ≥0∞ := ((1 ^ 53 : ℕ) : ℝ≥0∞) + (((1 + 1) ^ 53 : ℕ) : ℝ≥0∞) * halfSum 53 with hHG
  have hEg : ∑' g, (geometric ((C - 1) / C)).dist g * (((Nat.size g + 1) ^ 53 : ℕ) : ℝ≥0∞) ≤ HG :=
    tsum_geom_size _ hq0 hq1 1
  set R : ℝ≥0∞ := ((KR k b₁ * ((2 * m + 5) ^ 53 * 2 ^ 106) : ℕ) : ℝ≥0∞) * ((A + 1) ^ 53 : ℕ) with hR
  have hQs : ∀ s, (Q s : ℝ≥0∞) = R * (((s + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
    intro s
    have : Q s = KR k b₁ * ((2 * m + 5) ^ 53 * 2 ^ 106) * (A + 1) ^ 53 * (s + 1) ^ 53 := by
      simp only [hQ]
      generalize KR k b₁ = r
      generalize (2 * m + 5) ^ 53 = M5
      generalize (A + 1) ^ 53 = P
      generalize (s + 1) ^ 53 = S
      rw [show (2 : ℕ) ^ 106 = 2 ^ 53 * 2 ^ 53 by rw [← pow_add]]
      generalize (2 : ℕ) ^ 53 = T
      ring
    rw [this, Nat.cast_mul, Nat.cast_mul]
  -- one bound per base coin
  have hBnd : ∀ B : Bool, ((rd B : ℝ≥0∞) + (gc B + ∑' g, (geometric ((C - 1) / C)).dist g * (ps B g : ℝ≥0∞))) +
      ∑' g, (geometric ((C - 1) / C)).dist g * (tc B g : ℝ≥0∞) ≤ 6 * R + (KWG : ℝ≥0∞) * KR k b₁ * Y + 83 * R * HG := by
    intro B
    have h1 : (rd B : ℝ≥0∞) ≤ 6 * R := by
      calc (rd B : ℝ≥0∞) ≤ 6 * (Q 0 : ℝ≥0∞) := by exact_mod_cast hread B
        _ = 6 * R := by rw [hQs]; norm_num
    have h2 : ∑' g, (geometric ((C - 1) / C)).dist g * (ps B g : ℝ≥0∞) +
        ∑' g, (geometric ((C - 1) / C)).dist g * (tc B g : ℝ≥0∞) ≤ 83 * R * HG := by
      rw [← ENNReal.tsum_add]
      calc _ ≤ ∑' g, (geometric ((C - 1) / C)).dist g * (83 * R * (((Nat.size g + 1) ^ 53 : ℕ) : ℝ≥0∞)) := by
            refine tsum_le_tsum fun g => ?_
            rw [← mul_add]
            gcongr
            have a1 : (ps B g : ℝ≥0∞) ≤ 80 * (Q (Nat.size g) : ℝ≥0∞) := by exact_mod_cast hpost B g
            have a2 : (tc B g : ℝ≥0∞) ≤ 3 * (Q (Nat.size g) : ℝ≥0∞) := by exact_mod_cast htest B g
            calc (ps B g : ℝ≥0∞) + (tc B g : ℝ≥0∞) ≤ 80 * (Q (Nat.size g) : ℝ≥0∞) +
                  3 * (Q (Nat.size g) : ℝ≥0∞) := add_le_add a1 a2
              _ = 83 * R * (((Nat.size g + 1) ^ 53 : ℕ) : ℝ≥0∞) := by rw [hQs]; ring
        _ = 83 * R * ∑' g, (geometric ((C - 1) / C)).dist g * (((Nat.size g + 1) ^ 53 : ℕ) : ℝ≥0∞) := by
            rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun g => by ring
        _ ≤ 83 * R * HG := by gcongr
    calc ((rd B : ℝ≥0∞) + (gc B + ∑' g, (geometric ((C - 1) / C)).dist g * (ps B g : ℝ≥0∞))) +
          ∑' g, (geometric ((C - 1) / C)).dist g * (tc B g : ℝ≥0∞)
        = (rd B : ℝ≥0∞) + gc B + (∑' g, (geometric ((C - 1) / C)).dist g * (ps B g : ℝ≥0∞) +
          ∑' g, (geometric ((C - 1) / C)).dist g * (tc B g : ℝ≥0∞)) := by ring
      _ ≤ 6 * R + (KWG : ℝ≥0∞) * KR k b₁ * Y + 83 * R * HG := add_le_add (add_le_add h1 (hgeomB B)) h2
  -- the base coin, paid by the inflated base cost
  have hbase' : ((baseRS.rename (bvv ab)).den k b₀ τ0).cost 0 ≤
      2 * Kb * ((((b₀ + 1) ^ cb * 2 ^ cb : ℕ)) : ℝ≥0∞) * X := by
    refine hbR.2.trans ?_
    have hb2 : max b₀ (mszOut (bvv ab) τ0) + 1 ≤ (b₀ + 1) * 2 * (A + 1) := by
      have h1 := mszOut_bvv_le (walkH Cn Cd kn kd i 1 0) σin
      have h2 := msz_hs_le Cn Cd kn kd 0 i 0 0 1 0 0 (A + 1) hA1 hA2 hA3 hA4 (by simp) hsi
        (by simp) (by simp) (by simp) (by simp) (by simp)
      simp only [walkH] at h1
      rw [hτ0]
      have : max b₀ (mszOut (bvv ab) (Fin.append (walkH Cn Cd kn kd i 1 0) σin)) ≤ b₀ + (A + 1) := by
        simp only [walkH]; omega
      nlinarith
    have hpow : ((max b₀ (mszOut (bvv ab) τ0) + 1) ^ cb : ℕ) ≤ (b₀ + 1) ^ cb * 2 ^ cb * (A + 1) ^ cb := by
      rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left hb2 _
    have hc : base.cost e₁ + 1 ≤ 2 * base.cost e₁ := by rw [two_mul]; gcongr
    calc Kb * (((max b₀ (mszOut (bvv ab) τ0) + 1) ^ cb : ℕ) : ℝ≥0∞) * (base.cost e₁ + 1)
        ≤ Kb * (((b₀ + 1) ^ cb * 2 ^ cb * (A + 1) ^ cb : ℕ) : ℝ≥0∞) * (2 * base.cost e₁) := by
          gcongr <;> exact_mod_cast hpow
      _ = 2 * Kb * ((((b₀ + 1) ^ cb * 2 ^ cb : ℕ)) : ℝ≥0∞) * ((((A + 1) ^ cb : ℕ) : ℝ≥0∞) * base.cost e₁) := by
          rw [Nat.cast_mul ((b₀ + 1) ^ cb * 2 ^ cb) ((A + 1) ^ cb)]; ring
      _ ≤ _ := by gcongr
  -- the rest, paid by the inflated geometric cost
  have hrest : 6 * R + (KWG : ℝ≥0∞) * KR k b₁ * Y + 83 * R * HG ≤
      (KR k b₁ : ℝ≥0∞) * ((KWG : ℝ≥0∞) + (((2 * m + 5) ^ 53 * 2 ^ 106 : ℕ) : ℝ≥0∞) *
        (6 + 83 * (1 + 2 ^ 53 * halfSum 53))) * Y := by
    have hHG' : HG = 1 + 2 ^ 53 * halfSum 53 := by rw [hHG]; norm_num
    have hR' : R ≤ ((KR k b₁ : ℕ) : ℝ≥0∞) * (((2 * m + 5) ^ 53 * 2 ^ 106 : ℕ) : ℝ≥0∞) * Y := by
      rw [hR, Nat.cast_mul (KR k b₁)]; gcongr
    rw [hHG']
    generalize (KR k b₁ : ℝ≥0∞) = r at hR' ⊢
    generalize (((2 * m + 5) ^ 53 * 2 ^ 106 : ℕ) : ℝ≥0∞) = M at hR' ⊢
    generalize (1 + 2 ^ 53 * halfSum 53 : ℝ≥0∞) = H
    calc 6 * R + (KWG : ℝ≥0∞) * r * Y + 83 * R * H = (KWG : ℝ≥0∞) * r * Y + R * (6 + 83 * H) := by ring
      _ ≤ (KWG : ℝ≥0∞) * r * Y + r * M * Y * (6 + 83 * H) := by gcongr
      _ = r * ((KWG : ℝ≥0∞) + M * (6 + 83 * H)) * Y := by ring
  -- assembly
  rw [cost_bind]
  rw [show (∑' σ', ((walkStep baseRS o).den k b₀ τ0).dist σ' *
      (Rand.bind (Rand.work (condC k b₀ (.var (hv ab 18)) σ') 0) fun _ => Rand.pure σ').cost 0) =
      ∑' σ', ((walkStep baseRS o).den k b₀ τ0).dist σ' * (condC k b₀ (.var (hv ab 18)) σ' : ℝ≥0∞) from
    tsum_congr fun σ' => by rw [etest]]
  rw [hS, hTsum, add_assoc, ← ENNReal.tsum_add]
  have hsum : ∑' B, (base.dist B * ((rd B : ℝ≥0∞) + (gc B + ∑' g, (geometric ((C - 1) / C)).dist g * (ps B g : ℝ≥0∞))) +
      base.dist B * ∑' g, (geometric ((C - 1) / C)).dist g * (tc B g : ℝ≥0∞)) ≤
      6 * R + (KWG : ℝ≥0∞) * KR k b₁ * Y + 83 * R * HG := by
    calc _ = ∑' B, base.dist B * (((rd B : ℝ≥0∞) + (gc B + ∑' g, (geometric ((C - 1) / C)).dist g * (ps B g : ℝ≥0∞))) +
          ∑' g, (geometric ((C - 1) / C)).dist g * (tc B g : ℝ≥0∞)) := tsum_congr fun B => (mul_add _ _ _).symm
      _ ≤ _ := tsum_le_of_supp' base _ _ fun B _ => hBnd B
  exact add_le_add hbase' (hsum.trans hrest)

end Comp
end
end RM
end RegularSampling
