/-
  RD (full_proof.md IV.2) assembled: below every typical stage-`s` node, exposing the rows of `J ⊆ R_s`
  (`|J| ≤ η₁ D_s`) one at a time keeps every node near-regular, so TILT/RD applies at each step, with edge
  probabilities `λ(1 ± ε)`. `rd_main` turns per-row product-law bounds into a bound for the uniform graph. KFOLD-λ and
  JOINT-λ are proved from it.
-/
import RegularSampling.Full.RareDefs
import RegularSampling.Full.RowDom

namespace RegularSampling

namespace Rare

open Finset RegNode RowDom FullParams

variable {n : ℕ}

/-! ### Basic facts -/

/-- The global density `λ = d/(n − 1)` as a real number. -/
noncomputable abbrev lamR (n d : ℕ) : ℝ := (lam n d : ℝ)

theorem lamR_eq (n d : ℕ) : lamR n d = (d : ℝ) / ((n - 1 : ℕ) : ℝ) := by
  unfold lamR lam; push_cast; ring

theorem lamR_nonneg (n d : ℕ) : 0 ≤ lamR n d := by rw [lamR_eq]; positivity

theorem lamR_le_half {n d : ℕ} (h2 : 2 * d ≤ n - 1) : lamR n d ≤ 1 / 2 := by
  rw [lamR_eq]
  rcases Nat.eq_zero_or_pos (n - 1) with h | h
  · rw [h]; simp
  · rw [div_le_iff₀ (by exact_mod_cast h)]
    have : (2 * d : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith

theorem Dk_eq_lam (n d k : ℕ) : Dk n d k = lamR n d * ((k - 1 : ℕ) : ℝ) := rfl

theorem resDeg_expose_nat {d : ℕ} {w : RegNode n} {u : Fin n} {S : Finset (Fin n)} (hu : u ∈ w.residual)
    {i : Fin n} (hi : i ∈ w.residual) (hiu : i ≠ u) (hS : S ⊆ w.cands d u) :
    ((w.expose u S).resDeg d i : ℝ) = w.resDeg d i - if i ∈ S then 1 else 0 := by
  have h := resDeg_expose (d := d) hu hi hiu hS
  split_ifs at h ⊢ with hiS
  · have h' : ((w.expose u S).resDeg d i : ℚ) + 1 = w.resDeg d i := by linarith
    have h'' : (w.expose u S).resDeg d i + 1 = w.resDeg d i := by exact_mod_cast h'
    rw [← h'']; push_cast; ring
  · have h'' : (w.expose u S).resDeg d i = w.resDeg d i := by exact_mod_cast (by linarith : ((w.expose u S).resDeg d i : ℚ) = w.resDeg d i)
    rw [h'']; ring

/-- At the stage node of `G` with residual set `R_s`, the residual degree of `j ∈ R_s` is `y_j(s)`. -/
theorem resDeg_restrict {d s : ℕ} {G : Fin n → Fin n → Bool} (hG : G ∈ regAdj n d) {j : Fin n}
    (_hj : j ∈ suffix n s) : (restrictNode G (univ \ suffix n s)).resDeg d j = yk G j s := by
  classical
  have hG' : IsRegAdj n d G := by simpa [regAdj] using hG
  obtain ⟨hs, hdg, hdeg⟩ := hG'
  have hsplit := card_row_split (univ \ suffix n s) (fun i => G j i = true)
  rw [hdeg j] at hsplit
  have h1 : ((univ \ suffix n s).filter fun i => (restrictNode G (univ \ suffix n s)).A i j = true) =
      (univ \ suffix n s).filter fun i => G j i = true := by
    refine filter_congr fun i hi => ?_
    show ((if i ∈ univ \ suffix n s ∨ j ∈ univ \ suffix n s then G i j else false) = true) ↔ _
    simp only [hi, true_or, ↓reduceIte]; rw [hs]
  have h2 : ((univ \ (univ \ suffix n s)).filter fun i => G j i = true) =
      (suffix n s).filter fun i => i ≠ j ∧ G j i = true := by
    ext i
    simp only [mem_filter, mem_sdiff, mem_univ, true_and, not_not]
    constructor
    · rintro ⟨h, hG⟩; exact ⟨h, fun e => by rw [e, hdg] at hG; exact Bool.false_ne_true hG, hG⟩
    · rintro ⟨h, -, hG⟩; exact ⟨h, hG⟩
  unfold RegNode.resDeg yk
  show d - ((univ \ suffix n s).filter fun i => (restrictNode G (univ \ suffix n s)).A i j = true).card = _
  rw [h1]; rw [h2] at hsplit; omega

theorem residual_restrict (G : Fin n → Fin n → Bool) (R : Finset (Fin n)) :
    (restrictNode G (univ \ R)).residual = R := by
  ext i; simp [RegNode.residual, restrictNode]

/-! ### The invariant of the row exposure -/

section Inv

variable (d s : ℕ) (J : Finset (Fin n)) (η₁ : ℝ)

/-- The invariant of the row exposure below a stage-`s` node: `L` is the increasing list of rows of `J` still to
expose, the exposed rows of `R_s` are the others, and residual degrees are within `η₁ D_s + (s − m)` of `D_s`. -/
def RDInv (L : List (Fin n)) (w : RegNode n) : Prop :=
  w.Consistent d ∧ L.Pairwise (· < ·) ∧ (∀ x ∈ L, x ∈ J) ∧ (∀ x ∈ J, x ∉ L → ∀ y ∈ L, x < y) ∧
    w.residual = suffix n s \ J.filter (fun x => x ∉ L) ∧
    ∀ i ∈ w.residual, |(w.resDeg d i : ℝ) - Dk n d s| ≤ η₁ * Dk n d s + ((s : ℝ) - w.m)

variable {d s J η₁}

theorem RDInv.head_mem (hJ : J ⊆ suffix n s) {j : Fin n} {L : List (Fin n)} {w : RegNode n}
    (h : RDInv d s J η₁ (j :: L) w) : j ∈ w.residual := by
  obtain ⟨-, -, hLJ, -, hres, -⟩ := h
  rw [hres, mem_sdiff, mem_filter]
  exact ⟨hJ (hLJ j (List.mem_cons_self ..)), fun h => h.2 (List.mem_cons_self ..)⟩

theorem RDInv.residual_head {j : Fin n} {L : List (Fin n)} {w : RegNode n}
    (h : RDInv d s J η₁ (j :: L) w) : w.residual = suffix n s \ J.filter (· < j) := by
  obtain ⟨-, hpw, -, hlow, hres, -⟩ := h
  rw [hres]
  congr 1
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨hx, hxL⟩; exact ⟨hx, hlow x hx hxL j (List.mem_cons_self ..)⟩
  · rintro ⟨hx, hxj⟩
    refine ⟨hx, fun hmem => ?_⟩
    rcases List.mem_cons.1 hmem with rfl | hxL
    · exact lt_irrefl _ hxj
    · exact lt_asymm hxj ((List.pairwise_cons.1 hpw).1 x hxL)

theorem RDInv.card (hJ : J ⊆ suffix n s) (hs : s ≤ n) {L : List (Fin n)} {w : RegNode n}
    (h : RDInv d s J η₁ L w) : w.m + J.card = s + L.length := by
  classical
  obtain ⟨-, hpw, hLJ, -, hres, -⟩ := h
  have hnd : L.Nodup := hpw.imp ne_of_lt
  have h1 : J.filter (fun x => x ∈ L) = L.toFinset := by
    ext x; simp only [mem_filter, List.mem_toFinset]; exact ⟨fun h => h.2, fun h => ⟨hLJ x h, h⟩⟩
  have h2 := card_filter_add_card_filter_not (s := J) (fun x => x ∈ L)
  rw [h1, List.toFinset_card_of_nodup hnd] at h2
  have h3 : (suffix n s \ J.filter (fun x => x ∉ L)).card = s - (J.filter (fun x => x ∉ L)).card := by
    rw [card_sdiff_of_subset ((filter_subset _ _).trans hJ), card_suffix hs]
  have h4 : (J.filter (fun x => x ∉ L)).card ≤ s := by
    rw [← card_suffix hs]; exact card_le_card ((filter_subset _ _).trans hJ)
  unfold RegNode.m; rw [hres, h3]; omega

theorem RDInv.expose (hJ : J ⊆ suffix n s) {j : Fin n} {L : List (Fin n)} {w : RegNode n}
    (h : RDInv d s J η₁ (j :: L) w) {S : Finset (Fin n)} (hS : S ∈ w.nbhds d j) :
    RDInv d s J η₁ L (w.expose j S) := by
  have hj := h.head_mem hJ
  obtain ⟨hcons, hpw, hLJ, hlow, hres, hnear⟩ := h
  have hjL : j ∉ L := fun hj' => lt_irrefl _ ((List.pairwise_cons.1 hpw).1 j hj')
  have hSc : S ⊆ w.cands d j := (mem_powersetCard.1 hS).1
  refine ⟨consistent_expose hcons hj hS, (List.pairwise_cons.1 hpw).2,
    fun x hx => hLJ x (List.mem_cons_of_mem _ hx), fun x hx hxL y hy => ?_, ?_, fun i hi => ?_⟩
  · by_cases hxj : x = j
    · subst hxj; exact (List.pairwise_cons.1 hpw).1 y hy
    · exact hlow x hx (fun hmem => by
        rcases List.mem_cons.1 hmem with h' | h'
        · exact hxj h'
        · exact hxL h') y (List.mem_cons_of_mem _ hy)
  · rw [residual_expose hj, hres]
    ext i
    simp only [mem_erase, mem_sdiff, mem_filter, List.mem_cons, not_or, not_and, not_not]
    constructor
    · rintro ⟨hij, his, hiJ⟩; exact ⟨his, fun hiJ' => hiJ hiJ' hij⟩
    · rintro ⟨his, hiJ⟩
      refine ⟨fun e => ?_, his, fun hiJ' _ => hiJ hiJ'⟩
      subst e; exact hjL (hiJ (hLJ i (List.mem_cons_self ..)))
  · rw [residual_expose hj] at hi
    obtain ⟨hij, hiw⟩ := mem_erase.1 hi
    have hm : ((w.expose j S).m : ℝ) = w.m - 1 := by
      rw [m_expose hj]
      have : 1 ≤ w.m := card_pos.2 ⟨j, hj⟩
      push_cast [this]; ring
    rw [resDeg_expose_nat hj hiw hij hSc, hm]
    have := hnear i hiw
    rw [abs_le] at this ⊢
    constructor <;> split_ifs <;> linarith

end Inv

/-! ### Numerics of near-regular nodes -/

/-- `Ξ(e⁻⁸)`, QINV's constant at the weight ratio of MV around the regular point. -/
noncomputable abbrev Xi8 : ℝ := IM.xi (Real.exp (-8))

theorem Xi8_pos : 0 < Xi8 := by unfold Xi8 IM.xi; positivity

/-- The β\*-radius per unit of `η₁`: `ρ₀ = κ η₁`. -/
noncomputable abbrev kappa : ℝ := 12 * Xi8 * Real.exp 4

theorem kappa_pos : 0 < kappa := by unfold kappa; have := Xi8_pos; positivity

theorem near_real {l D s cm J η₁ : ℝ} (hl0 : 0 < l) (hl : l ≤ 1 / 2) (hD : D = l * (s - 1)) (hDpos : 0 < D)
    (hη0 : 0 < η₁) (hη : η₁ ≤ 1 / 30) (hJ : J ≤ η₁ * D) (hsm0 : 0 ≤ s - cm) (hsm : s - cm ≤ J) :
    D / 2 ≤ l * (cm - 1) ∧ s / 2 ≤ cm ∧
      ∀ y : ℝ, |y - D| ≤ η₁ * D + (s - cm) → |y - l * (cm - 1)| ≤ 3 * η₁ * D := by
  have hlsm : l * (s - cm) ≤ J / 2 := by nlinarith
  have hl1 : l * (cm - 1) = D - l * (s - cm) := by rw [hD]; ring
  refine ⟨by rw [hl1]; nlinarith, ?_, fun y hy => ?_⟩
  · have hs1 : 1 < s := by
      by_contra h; push Not at h
      have : l * (s - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hl0.le (by linarith)
      linarith
    have : D ≤ s / 2 := by rw [hD]; nlinarith
    nlinarith
  · rw [abs_le] at hy ⊢
    have : 0 ≤ l * (s - cm) := mul_nonneg hl0.le hsm0
    constructor <;> nlinarith

theorem nrRadius_le {cm : ℕ} {l D η₁ : ℝ} (hl0 : 0 < l) (hl : l ≤ 1 / 2) (hDpos : 0 < D) (hη0 : 0 ≤ η₁)
    (hD2 : D / 2 ≤ l * ((cm : ℝ) - 1)) : IM.nrRadius cm l (3 * η₁ * D) ≤ kappa * η₁ := by
  unfold IM.nrRadius kappa
  have he : Real.exp (-4) * Real.exp 4 = 1 := by rw [← Real.exp_add]; norm_num
  have hpos : 0 < ((cm : ℝ) - 1) * (Real.exp (-4) * (l * (1 - l))) := by
    have : 0 < l * ((cm : ℝ) - 1) := by linarith
    have h1 : 0 < (cm : ℝ) - 1 := by
      by_contra h; push Not at h; nlinarith
    have : 0 < 1 - l := by linarith
    positivity
  rw [div_le_iff₀ hpos]
  have hX := Xi8_pos
  have h4 := Real.exp_pos 4
  have h4' := Real.exp_pos (-4)
  -- `(cm − 1) e⁻⁴ l (1 − l) ≥ e⁻⁴ D/4`
  have hden : Real.exp (-4) * D / 4 ≤ ((cm : ℝ) - 1) * (Real.exp (-4) * (l * (1 - l))) := by
    have : D / 4 ≤ l * ((cm : ℝ) - 1) * (1 - l) := by nlinarith
    nlinarith
  calc 3 * η₁ * D * Xi8 = 12 * Xi8 * (Real.exp (-4) * Real.exp 4) * η₁ * (D / 4) := by rw [he]; ring
    _ = 12 * Xi8 * Real.exp 4 * η₁ * (Real.exp (-4) * D / 4) := by ring
    _ ≤ 12 * Xi8 * Real.exp 4 * η₁ * (((cm : ℝ) - 1) * (Real.exp (-4) * (l * (1 - l)))) := by
        gcongr

theorem rpow_le_lam {B σ l x : ℝ} {m : ℕ} (hB : 0 < B) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hm : 1 ≤ m)
    (hBm : B * (m : ℝ) ^ σ ≤ l * ((m : ℝ) - 1)) (hx : (m : ℝ) / 2 ≤ x) : B / 8 * x ^ (σ - 1) ≤ l / 4 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm2 : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  have h1 : x ^ (σ - 1) ≤ ((m : ℝ) / 2) ^ (σ - 1) := Real.rpow_le_rpow_of_nonpos hm2 hx (by linarith)
  have h2 : ((m : ℝ) / 2) ^ (σ - 1) = ((m : ℝ) / 2) ^ σ / ((m : ℝ) / 2) := Real.rpow_sub_one hm2.ne' σ
  have h3 : ((m : ℝ) / 2) ^ σ ≤ (m : ℝ) ^ σ := Real.rpow_le_rpow hm2.le (by linarith) hσ0.le
  have h4 : 0 < (m : ℝ) ^ σ := Real.rpow_pos_of_pos hm0 σ
  have h5 : x ^ (σ - 1) ≤ 2 * (m : ℝ) ^ σ / m := by
    rw [h2] at h1
    calc x ^ (σ - 1) ≤ ((m : ℝ) / 2) ^ σ / ((m : ℝ) / 2) := h1
      _ ≤ (m : ℝ) ^ σ / ((m : ℝ) / 2) := by gcongr
      _ = 2 * (m : ℝ) ^ σ / m := by field_simp
  have hl : 0 ≤ l := by
    by_contra h; push Not at h
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by linarith
    have := mul_nonpos_of_nonpos_of_nonneg h.le hm1
    nlinarith [mul_pos hB h4]
  have h6 : B * (m : ℝ) ^ σ / m ≤ l := by
    rw [div_le_iff₀ hm0]; nlinarith
  calc B / 8 * x ^ (σ - 1) ≤ B / 8 * (2 * (m : ℝ) ^ σ / m) := by gcongr
    _ = (B * (m : ℝ) ^ σ / m) / 4 := by ring
    _ ≤ l / 4 := by linarith

/-- Positivity of the density from `B m^σ ≤ D_m`. -/
theorem dens_facts {B σ : ℝ} {d m s : ℕ} (hB : 0 < B) (hm : 1 ≤ m) (hms : m ≤ s) (h2 : 2 * d ≤ n - 1)
    (hBm : B * (m : ℝ) ^ σ ≤ Dk n d m) :
    0 < lamR n d ∧ lamR n d ≤ 1 / 2 ∧ 2 ≤ m ∧ Dk n d m = lamR n d * ((m : ℝ) - 1) ∧
      Dk n d s = lamR n d * ((s : ℝ) - 1) ∧ 0 < Dk n d m ∧ Dk n d m ≤ Dk n d s := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < Dk n d m := lt_of_lt_of_le (mul_pos hB (Real.rpow_pos_of_pos hm0 σ)) hBm
  have hl := lamR_le_half h2
  have hDm : Dk n d m = lamR n d * ((m : ℝ) - 1) := by rw [Dk_eq_lam, Nat.cast_sub hm]; simp
  have hDs : Dk n d s = lamR n d * ((s : ℝ) - 1) := by rw [Dk_eq_lam, Nat.cast_sub (hm.trans hms)]; simp
  have hm2 : 2 ≤ m := by
    by_contra h; push Not at h
    have : m = 1 := by omega
    rw [hDm, this] at hpos; simp at hpos
  have hl0 : 0 < lamR n d := by
    rw [hDm] at hpos
    have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
    exact pos_of_mul_pos_left hpos this.le
  refine ⟨hl0, hl, hm2, hDm, hDs, hpos, ?_⟩
  rw [hDm, hDs]
  have : (m : ℝ) ≤ s := by exact_mod_cast hms
  nlinarith

/-- **RD's hypotheses at a node of the row exposure**: II.1 (via MV), the size bound for TILT/RD, the β\* radius,
and residual degrees in `(0, 2D_s]`. -/
theorem node_ok {σ B η₁ : ℝ} {m₀r d s m : ℕ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B)
    (hm : 2 * (m₀r + 6) ≤ m) (hms : m ≤ s) (hsn : s ≤ n) (h2 : 2 * d ≤ n - 1)
    (hBm : B * (m : ℝ) ^ σ ≤ Dk n d m) {J : Finset (Fin n)} (hJc : (J.card : ℝ) ≤ η₁ * Dk n d s)
    (hη0 : 0 < η₁) (hη1 : η₁ ≤ 1 / 30) (hηκ : kappa * η₁ ≤ 1 / 2) (hnd : Even (n * d))
    {c : RegNode n} (hc : c.Consistent d) (hcs : c.residual ⊆ suffix n s) (hcJ : (s : ℝ) - c.m ≤ J.card)
    (hnear : ∀ i ∈ c.residual, |(c.resDeg d i : ℝ) - Dk n d s| ≤ η₁ * Dk n d s + ((s : ℝ) - c.m)) :
    IM.IIone σ (B / 8) 1 (resSeq d c) ∧ m₀r ≤ c.m ∧
      (∀ i ∈ c.residual, |betaAt d c i - Real.log (lamR n d / (1 - lamR n d)) / 2| ≤ kappa * η₁) ∧
      ∀ i ∈ c.residual, 0 < c.resDeg d i ∧ (c.resDeg d i : ℝ) ≤ 2 * Dk n d s := by
  obtain ⟨hl0, hl, hm2, hDm, hDs, hDmpos, hDmDs⟩ := dens_facts hB (by omega) hms h2 hBm
  have hDpos : 0 < Dk n d s := hDmpos.trans_le hDmDs
  have hcm : c.m ≤ s := by
    unfold RegNode.m; rw [← card_suffix hsn]; exact card_le_card hcs
  have hcm' : (c.m : ℝ) ≤ s := by exact_mod_cast hcm
  have hsm0 : (0 : ℝ) ≤ (s : ℝ) - c.m := by linarith
  obtain ⟨hD2, hs2, hnear'⟩ := near_real hl0 hl hDs hDpos hη0 hη1 hJc hsm0 hcJ
  have hmc : (m : ℝ) / 2 ≤ c.m := by
    have : (m : ℝ) ≤ s := by exact_mod_cast hms
    linarith
  have hmc' : m₀r + 6 ≤ c.m := by
    have : ((m₀r + 6 : ℕ) : ℝ) ≤ c.m := by
      have : ((2 * (m₀r + 6) : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
      push_cast at this ⊢; linarith
    exact_mod_cast this
  set a := 3 * η₁ * Dk n d s with ha_def
  have hy : ∀ i ∈ c.residual, |(c.resDeg d i : ℝ) - lamR n d * ((c.m : ℝ) - 1)| ≤ a := fun i hi =>
    hnear' _ (hnear i hi)
  have ha : a ≤ lamR n d * ((c.m : ℝ) - 1) / 5 := by rw [ha_def]; nlinarith
  have hρ := nrRadius_le (cm := c.m) hl0 hl hDpos hη0.le hD2
  have hρ1 : IM.nrRadius c.m (lamR n d) a < 1 := by rw [ha_def]; linarith
  have hC : 2 * IM.nrRadius c.m (lamR n d) a ≤ 1 := by rw [ha_def]; linarith
  have hBm' : B * (m : ℝ) ^ σ ≤ lamR n d * ((m : ℝ) - 1) := hDm ▸ hBm
  have hBc := rpow_le_lam hB hσ0 hσ1 (by omega) hBm' hmc
  have hII := node_IIone d c (by omega) σ (B / 8) 1 (lamR n d) a hl0 hl hy ha hρ1 hC hBc (even_resSum hc hnd)
  have hβ := (node_beta d c (by omega) (lamR n d) a hl0 (by linarith) hy hρ1).1
  refine ⟨hII, by omega, fun i hi => (hβ i hi).trans hρ, fun i hi => ?_⟩
  have h := hy i hi
  rw [abs_le] at h
  have hlc : lamR n d * ((c.m : ℝ) - 1) ≤ Dk n d s := by
    rw [hDs]; nlinarith
  constructor
  · have : (0 : ℝ) < c.resDeg d i := by rw [ha_def] at h; nlinarith
    exact_mod_cast this
  · rw [ha_def] at h; nlinarith

/-! ### RD along the rows of `J` -/

/-- The conclusion of `rd_step` for `C = 1`. -/
def RDStep (σ B : ℝ) (m₀ : ℕ) (K₃ : ℝ) : Prop :=
  ∀ n d (v : RegNode n), v.Consistent d → m₀ ≤ v.m → IM.IIone σ B 1 (resSeq d v) →
    ∀ u ∈ v.residual, (∀ S ∈ v.nbhds d u, IM.IIone σ B 1 (resSeq d (v.expose u S))) →
      ∀ E ⊆ v.nbhds d u,
        ∑ S ∈ E, (((v.expose u S).completions d).card : ℝ) ≤
          2 * Real.exp K₃ * (4 * Real.sqrt (v.resDeg d u) + 1) * prodLaw d v u E * (v.completions d).card

/-- The per-row obligation: at every node exposing `j` (whose exposed part of `R_s` is the rows of `J` below `j`),
with edge probabilities `λ(1 ± ε)`, `C_s E_prod[f_j] ≤ b_j`. -/
def RowOK (d s : ℕ) (J : Finset (Fin n)) (ε Cs : ℝ) (f : Fin n → Finset (Fin n) → ℝ) (b : Fin n → ℝ)
    (j : Fin n) : Prop :=
  ∀ w : RegNode n, w.residual = suffix n s \ J.filter (· < j) →
    (∀ i ∈ w.residual.erase j, (1 - ε) * lamR n d ≤ pEdge d w j i ∧ pEdge d w j i ≤ (1 + ε) * lamR n d ∧
      (1 - ε) * (1 - lamR n d) ≤ 1 - pEdge d w j i) →
    Cs * prodE (w.residual.erase j) (pEdge d w j) (fun S => f j (S ∪ eRow w j)) ≤ b j

theorem exp_close {x ε : ℝ} (hx0 : 0 ≤ x) (hx : 4 * x ≤ ε) (hx1 : 2 * x ≤ 1) :
    Real.exp (2 * x) ≤ 1 + ε ∧ 1 - ε ≤ Real.exp (-(2 * x)) := by
  have h1 := Real.abs_exp_sub_one_le (x := 2 * x) (by rw [abs_of_nonneg (by linarith)]; exact hx1)
  have h2 := Real.abs_exp_sub_one_le (x := -(2 * x)) (by rw [abs_neg, abs_of_nonneg (by linarith)]; exact hx1)
  rw [abs_le] at h1 h2
  rw [abs_of_nonneg (by linarith)] at h1
  rw [abs_neg, abs_of_nonneg (by linarith)] at h2
  constructor <;> linarith [h1.2, h2.1]

/-- **One step of RD** at a node of the row exposure. -/
theorem rd_step_ok {σ B η₁ ε K₃ : ℝ} {m₀r d s m : ℕ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B)
    (hrd : RDStep σ (B / 8) m₀r K₃)
    (hm : 2 * (m₀r + 6) ≤ m) (hms : m ≤ s) (hsn : s ≤ n) (h2 : 2 * d ≤ n - 1)
    (hBm : B * (m : ℝ) ^ σ ≤ Dk n d m) {J : Finset (Fin n)} (hJ : J ⊆ suffix n s)
    (hJc : (J.card : ℝ) ≤ η₁ * Dk n d s)
    (hη0 : 0 < η₁) (hη1 : η₁ ≤ 1 / 30) (hηκ : kappa * η₁ ≤ 1 / 2) (hηε : 4 * (kappa * η₁) ≤ ε)
    (hnd : Even (n * d)) {f : Fin n → Finset (Fin n) → ℝ} {b : Fin n → ℝ} (hf : ∀ u N, 0 ≤ f u N)
    {j : Fin n} {L : List (Fin n)} {w : RegNode n} (hinv : RDInv d s J η₁ (j :: L) w)
    (hrow : RowOK d s J ε (2 * Real.exp (K₃ + Real.log 2) * (4 * Real.sqrt (Dk n d s) + 1)) f b j) :
    ∑ G ∈ w.completions d, f j (nbhd G j) ≤ b j * (w.completions d).card := by
  classical
  obtain ⟨hl0, hl, -, -, hDs, hDmpos, hDmDs⟩ := dens_facts hB (by omega) hms h2 hBm
  have hDpos : 0 < Dk n d s := hDmpos.trans_le hDmDs
  have hj := hinv.head_mem hJ
  have hres := hinv.residual_head
  have hcard := hinv.card hJ hsn
  have hsub : w.residual ⊆ suffix n s := by rw [hres]; exact sdiff_subset
  have hcJ : (s : ℝ) - w.m ≤ J.card := by
    have : ((w.m + J.card : ℕ) : ℝ) = ((s + (j :: L).length : ℕ) : ℝ) := by rw [hcard]
    push_cast at this; simp only [List.length_cons] at this; push_cast at this; linarith
  obtain ⟨hIIw, hm0w, hβw, hdegw⟩ := node_ok hσ0 hσ1 hB hm hms hsn h2 hBm hJc hη0 hη1 hηκ hnd hinv.1 hsub hcJ
    hinv.2.2.2.2.2
  -- II.1 at every child
  have hch : ∀ S ∈ w.nbhds d j, IM.IIone σ (B / 8) 1 (resSeq d (w.expose j S)) := by
    intro S hS
    have hinvS := hinv.expose hJ hS
    have hcardS := hinvS.card hJ hsn
    have hsubS : (w.expose j S).residual ⊆ suffix n s := by rw [hinvS.2.2.2.2.1]; exact sdiff_subset
    have hcJS : (s : ℝ) - (w.expose j S).m ≤ J.card := by
      have : (((w.expose j S).m + J.card : ℕ) : ℝ) = ((s + L.length : ℕ) : ℝ) := by rw [hcardS]
      push_cast at this; linarith
    exact (node_ok hσ0 hσ1 hB hm hms hsn h2 hBm hJc hη0 hη1 hηκ hnd hinvS.1 hsubS hcJS
      hinvS.2.2.2.2.2).1
  have hrd' := hrd n d w hinv.1 hm0w hIIw j hj hch
  set K := 2 * Real.exp K₃ * (4 * Real.sqrt (w.resDeg d j) + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  have hone := one_row hj K hK0 hrd' (f j) (hf j)
  -- the candidates are all other residual vertices
  have hcands : w.cands d j = w.residual.erase j := by
    unfold RegNode.cands
    exact filter_true_of_mem fun i hi => (hdegw i (mem_erase.1 hi).2).1
  rw [hcands] at hone
  have hp01 : ∀ i ∈ w.residual.erase j, 0 ≤ pEdge d w j i ∧ pEdge d w j i ≤ 1 := fun i _ =>
    ⟨(logistic_pos _).le, (logistic_lt_one _).le⟩
  have hP : 0 ≤ prodE (w.residual.erase j) (pEdge d w j) (fun S => f j (S ∪ eRow w j)) :=
    sum_nonneg fun S _ => mul_nonneg (hf _ _) (weight_nonneg hp01 S)
  -- `K ≤ C_s`
  have hKC : K ≤ 2 * Real.exp (K₃ + Real.log 2) * (4 * Real.sqrt (Dk n d s) + 1) := by
    rw [hK, Real.exp_add, Real.exp_log two_pos]
    have hy := (hdegw j hj).2
    have hsq : Real.sqrt (w.resDeg d j) ≤ 2 * Real.sqrt (Dk n d s) := by
      calc Real.sqrt (w.resDeg d j) ≤ Real.sqrt (2 * Dk n d s) := Real.sqrt_le_sqrt hy
        _ = Real.sqrt 2 * Real.sqrt (Dk n d s) := Real.sqrt_mul (by norm_num) _
        _ ≤ 2 * Real.sqrt (Dk n d s) := by
            gcongr
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have he := Real.exp_pos K₃
    have hs0 := Real.sqrt_nonneg (Dk n d s)
    nlinarith
  -- the edge probabilities
  obtain ⟨he1, he2⟩ := exp_close (mul_nonneg kappa_pos.le hη0.le) hηε (by linarith)
  have hpE : ∀ i ∈ w.residual.erase j, (1 - ε) * lamR n d ≤ pEdge d w j i ∧
      pEdge d w j i ≤ (1 + ε) * lamR n d ∧ (1 - ε) * (1 - lamR n d) ≤ 1 - pEdge d w j i := by
    intro i hi
    obtain ⟨p1, p2, p3, -⟩ := node_pEdge d w (lamR n d) (kappa * η₁) hl0 (by linarith) hβw hj (mem_erase.1 hi).2
    have hl1 : 0 ≤ 1 - lamR n d := by linarith
    refine ⟨le_trans (mul_le_mul_of_nonneg_right he2 hl0.le) p1,
      p2.trans (mul_le_mul_of_nonneg_right he1 hl0.le), le_trans (mul_le_mul_of_nonneg_right he2 hl1) p3⟩
  have hrowj := hrow w hres hpE
  have hN : (0 : ℝ) ≤ (w.completions d).card := by positivity
  calc ∑ G ∈ w.completions d, f j (nbhd G j)
      ≤ K * prodE (w.residual.erase j) (pEdge d w j) (fun S => f j (S ∪ eRow w j)) * (w.completions d).card :=
        hone
    _ ≤ 2 * Real.exp (K₃ + Real.log 2) * (4 * Real.sqrt (Dk n d s) + 1) *
          prodE (w.residual.erase j) (pEdge d w j) (fun S => f j (S ∪ eRow w j)) * (w.completions d).card := by
        gcongr
    _ ≤ b j * (w.completions d).card := mul_le_mul_of_nonneg_right hrowj hN

theorem prod_sort_eq {M : Type*} [CommMonoid M] (J : Finset (Fin n)) (g : Fin n → M) :
    ((J.sort (· ≤ ·)).map g).prod = ∏ j ∈ J, g j := by
  rw [Finset.prod_eq_multiset_prod, ← Finset.sort_eq J (· ≤ ·), Multiset.map_coe, Multiset.prod_coe]

open Classical in
/-- **RD (IV.2), assembled.** There is `K₃` such that for every `ε > 0` there is `η₁* > 0` such that for `η₁ ≤ η₁*`
(and `m` large, `D_m ≥ B m^σ`): for `J ⊆ R_s` with `|J| ≤ η₁ D_s`, if every row satisfies the per-row product-law
bound `RowOK` with `C_s = 2e^{K₃}(4√D_s + 1)`, then `E[1_{Typ_s} Π_{j ∈ J} f_j(N(j))] ≤ Π_j b_j`. -/
theorem rd_main (σ B : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hB : 0 < B) :
    ∃ K₃ : ℝ, ∀ ε : ℝ, 0 < ε → ∃ η₁s : ℝ, 0 < η₁s ∧ ∀ η₁ : ℝ, 0 < η₁ → η₁ ≤ η₁s → ∃ m₀ : ℕ,
      ∀ n d, 2 * d ≤ n - 1 → ∀ m s, m₀ ≤ m → m ≤ s → s ≤ n → B * (m : ℝ) ^ σ ≤ Dk n d m →
        ∀ J : Finset (Fin n), J ⊆ suffix n s → (J.card : ℝ) ≤ η₁ * Dk n d s →
          ∀ (f : Fin n → Finset (Fin n) → ℝ) (b : Fin n → ℝ), (∀ u N, 0 ≤ f u N) → (∀ u, 0 ≤ b u) →
            (∀ j ∈ J, RowOK d s J ε (2 * Real.exp K₃ * (4 * Real.sqrt (Dk n d s) + 1)) f b j) →
            ∑ G ∈ regAdj n d, (if Typ d η₁ s G then ∏ j ∈ J, f j (nbhd G j) else 0) ≤
              (∏ j ∈ J, b j) * (regAdj n d).card := by
  obtain ⟨m₀r, K₃', hrd⟩ := FullParams.rd_step σ (B / 8) 1 hσ0 hσ1 (by positivity) one_pos
  have hrd' : RDStep σ (B / 8) m₀r K₃' := hrd
  refine ⟨K₃' + Real.log 2, fun ε hε => ⟨min (1 / 30) (min (1 / (2 * kappa)) (ε / (4 * kappa))),
    by have := kappa_pos; positivity, fun η₁ hη0 hη => ⟨2 * (m₀r + 6), ?_⟩⟩⟩
  intro n d h2 m s hm hms hsn hBm J hJ hJc f b hf hb hrow
  have hk := kappa_pos
  have hη1 : η₁ ≤ 1 / 30 := hη.trans (min_le_left _ _)
  have hηκ : kappa * η₁ ≤ 1 / 2 := by
    have : η₁ ≤ 1 / (2 * kappa) := hη.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hηε : 4 * (kappa * η₁) ≤ ε := by
    have : η₁ ≤ ε / (4 * kappa) := hη.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hbP : 0 ≤ ∏ j ∈ J, b j := prod_nonneg fun j _ => hb j
  set E := univ \ suffix n s with hE
  have hN : ((regAdj n d).card : ℝ) =
      ∑ v ∈ (regAdj n d).image (restrictNode · E), ((v.completions d).card : ℝ) := by
    have := sum_regAdj_restrict d E (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_eq_mul, mul_one] at this
    exact this
  rw [sum_regAdj_restrict d E, hN, mul_sum]
  refine sum_le_sum fun v hv => ?_
  obtain ⟨G₀, hG₀, rfl⟩ := mem_image.1 hv
  have hnd := even_nd hG₀
  -- `Typ_s` is a property of the stage node
  have hTyp : ∀ G ∈ (restrictNode G₀ E).completions d,
      (Typ d η₁ s G ↔ ∀ j ∈ suffix n s, |((restrictNode G₀ E).resDeg d j : ℝ) - Dk n d s| ≤ η₁ * Dk n d s) := by
    intro G hG
    obtain ⟨hGr, heq⟩ := mem_completions_restrict.1 hG
    unfold Typ
    refine forall₂_congr fun j hj => ?_
    rw [← heq, resDeg_restrict hGr hj]
  by_cases hT : ∀ j ∈ suffix n s, |((restrictNode G₀ E).resDeg d j : ℝ) - Dk n d s| ≤ η₁ * Dk n d s
  · rw [sum_congr rfl fun G hG => by rw [if_pos ((hTyp G hG).2 hT)]]
    have hL := row_iter d (RDInv d s J η₁) f b hf hb (fun u L w h => h.head_mem hJ)
      (fun u L w h => rd_step_ok hσ0 hσ1 hB hrd' hm hms hsn h2 hBm hJ hJc hη0 hη1 hηκ hηε hnd hf h
        (hrow u (h.2.2.1 u (List.mem_cons_self ..))))
      (fun u L w S h hS => h.expose hJ hS) (J.sort (· ≤ ·)) (restrictNode G₀ E) ?_
    · simp only [prod_sort_eq] at hL; exact hL
    · -- the base node satisfies the invariant
      refine ⟨restrict_consistent hG₀ E, (Finset.sortedLT_sort J).pairwise, fun x hx => (mem_sort _).1 hx,
        fun x hx hxL => absurd ((mem_sort _).2 hx) hxL, ?_, fun i hi => ?_⟩
      · rw [hE, residual_restrict]
        have : J.filter (fun x => x ∉ J.sort (· ≤ ·)) = ∅ :=
          filter_false_of_mem fun x hx => not_not.2 ((mem_sort _).2 hx)
        rw [this, sdiff_empty]
      · rw [hE, residual_restrict] at hi
        have hm' : (restrictNode G₀ E).m = s := by
          unfold RegNode.m; rw [hE, residual_restrict, card_suffix hsn]
        rw [hm', sub_self, add_zero]
        exact hT i hi
  · rw [sum_eq_zero fun G hG => by rw [if_neg (fun h => hT ((hTyp G hG).1 h))]]
    exact mul_nonneg hbP (by positivity)

end Rare

end RegularSampling
