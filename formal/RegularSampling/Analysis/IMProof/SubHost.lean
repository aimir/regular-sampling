/-
  [IM] Lemma `thirdcut` (notes/im_explicit.md, Lemma CUT3): the host `G` restricted to the complement of a set `S` of
  coordinates (`Host.induce`, indexed by `Fin |Sᶜ|` through the increasing enumeration `ec S`), the splitting of
  `∫ dθ` into `S`- and `Sᶜ`-coordinates (`lintegral_split`), and the comparison of Gaussian integrals
  `∫ e^{−φᵀQ_{Sᶜ}φ/2} ≤ e^{O(|S|)} (C Λ m)^{|S|/2} ∫ e^{−θᵀQθ/2}` (`gauss_compare`; in place of [IM]'s determinant
  estimate: reflecting the `S`-coordinates removes the cross terms, a Fischer-type inequality).
-/
import RegularSampling.Analysis.IMProof.Quartic

namespace RegularSampling.IM

namespace MainAux

open Finset Matrix MeasureTheory

variable {m : ℕ}

/-! ### The complement of `S` -/

/-- The increasing enumeration of `Sᶜ`. -/
noncomputable def eS (S : Finset (Fin m)) : Fin (Sᶜ).card ≃o {x // x ∈ Sᶜ} := Sᶜ.orderIsoOfFin rfl

/-- The increasing enumeration of `Sᶜ`, as a map into `Fin m`. -/
noncomputable def ec (S : Finset (Fin m)) (a : Fin (Sᶜ).card) : Fin m := (eS S a : Fin m)

theorem ec_not_mem (S : Finset (Fin m)) (a : Fin (Sᶜ).card) : ec S a ∉ S := by
  have := (eS S a).2
  rwa [mem_compl] at this

theorem ec_strictMono (S : Finset (Fin m)) : StrictMono (ec S) := fun _ _ h => (eS S).strictMono h

theorem ec_injective (S : Finset (Fin m)) : Function.Injective (ec S) := (ec_strictMono S).injective

theorem sum_compl_eq (S : Finset (Fin m)) {M : Type*} [AddCommMonoid M] (f : Fin m → M) :
    ∑ j ∈ Sᶜ, f j = ∑ a, f (ec S a) := by
  rw [← Finset.sum_coe_sort]
  exact (Equiv.sum_comp (eS S).toEquiv (fun x => f x)).symm

/-- `G` restricted to the vertices `e(Fin N)`. -/
def induceHost (G : Host m) {N : ℕ} (e : Fin N → Fin m) : Host N where
  adj a b := G.adj (e a) (e b)
  symm _ _ := G.symm _ _
  loopless _ := G.loopless _

theorem induce_nearComplete (G : Host m) (hG : G.IsNearComplete 2) {N : ℕ} {e : Fin N → Fin m}
    (he : StrictMono e) : (induceHost G e).IsNearComplete 2 := by
  unfold Host.IsNearComplete at *
  refine le_trans (card_le_card_of_injOn (fun p => (e p.1, e p.2)) ?_ ?_) hG
  · intro p hp
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp ⊢
    exact ⟨he hp.1, hp.2⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (he.injective h.1) (he.injective h.2)

/-! ### Splitting the integral -/

/-- The enumeration of `Sᶜ` as an equivalence onto `{x // x ∉ S}`. -/
noncomputable def eS' (S : Finset (Fin m)) : Fin (Sᶜ).card ≃ {x : Fin m // x ∉ S} :=
  (eS S).toEquiv.trans (Equiv.subtypeEquivRight fun _ => mem_compl)

theorem coe_eS' (S : Finset (Fin m)) (a : Fin (Sᶜ).card) : (eS' S a : Fin m) = ec S a := rfl

/-- **Fubini** for `θ ↦ f(θ|_S) g(θ ∘ ec S)`. -/
theorem lintegral_split (S : Finset (Fin m)) (f : ({i : Fin m // ¬ i ∉ S} → ℝ) → ENNReal)
    (g : (Fin (Sᶜ).card → ℝ) → ENNReal) (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ θ : Fin m → ℝ, f (fun i => θ i) * g (fun a => θ (ec S a)) = (∫⁻ x, f x) * ∫⁻ φ, g φ := by
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => (volume : Measure ℝ)) (· ∉ S)
  have hgm : Measurable fun x : (i : {x : Fin m // x ∉ S}) → ℝ => g (fun a => x (eS' S a)) :=
    hg.comp (measurable_pi_iff.mpr fun a => measurable_pi_apply _)
  have h1 := hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (fun z => g (fun a => z.1 (eS' S a)) * f z.2)
  rw [lintegral_prod_mul hgm.aemeasurable hf.aemeasurable] at h1
  have hpc := volume_measurePreserving_piCongrLeft (fun _ : {x : Fin m // x ∉ S} => ℝ) (eS' S)
  have h2 := hpc.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
    (fun x : (i : {x : Fin m // x ∉ S}) → ℝ => g fun a => x (eS' S a))
  have h3 : ∫⁻ φ : Fin (Sᶜ).card → ℝ, g φ =
      ∫⁻ φ : Fin (Sᶜ).card → ℝ, g fun a => (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (eS' S)) φ (eS' S a) :=
    lintegral_congr fun φ => by
      congr 1; funext a
      exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ) (eS' S) φ a).symm
  rw [h3, h2, mul_comm]
  convert h1 using 2
  · funext θ; rw [mul_comm]; rfl

/-! ### Comparing Gaussian integrals -/

theorem integrable_gw {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) : Integrable (GaussAux.gw Q) := by
  have := GaussAux.integrable_mono_gw hQ []
  simpa [GaussAux.mono] using this

theorem qf_eq_sum {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (θ : Fin n → ℝ) :
    GaussAux.qf Q θ = ∑ j, ∑ k, θ j * Q j k * θ k := by
  unfold GaussAux.qf
  simp only [dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- Negate the `S`-coordinates. -/
def reflS (S : Finset (Fin m)) (θ : Fin m → ℝ) : Fin m → ℝ := fun j => if j ∈ S then -θ j else θ j

theorem measurePreserving_reflS (S : Finset (Fin m)) :
    MeasurePreserving (reflS S) (volume : Measure (Fin m → ℝ)) volume := by
  have h : ∀ j : Fin m, MeasurePreserving (fun x : ℝ => if j ∈ S then -x else x) volume volume := fun j => by
    by_cases hj : j ∈ S
    · simp only [hj, if_true]; exact Measure.measurePreserving_neg volume
    · simp only [hj, if_false]; exact MeasurePreserving.id volume
  exact measurePreserving_pi (fun _ => volume) (fun _ => volume) h

theorem integral_gw_smul {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) {c : ℝ} (hc : 0 < c) :
    ∫ x, GaussAux.gw (c • Q) x = (c ^ n) ^ (-(1 : ℝ) / 2) * ∫ x, GaussAux.gw Q x := by
  rw [GaussAux.integral_gw (hQ.smul hc), GaussAux.integral_gw hQ, det_smul, Fintype.card_fin,
    Real.mul_rpow (by positivity) hQ.det_pos.le]
  ring

/-- `qf Q (reflS θ) + qf Q θ = 2 A(θ)`, `A` the part of the form inside `S × S` and `Sᶜ × Sᶜ`. -/
theorem qf_reflS_add (S : Finset (Fin m)) (Q : Matrix (Fin m) (Fin m) ℝ) (θ : Fin m → ℝ) :
    GaussAux.qf Q (reflS S θ) + GaussAux.qf Q θ =
      2 * (∑ j ∈ S, ∑ k ∈ S, θ j * Q j k * θ k + ∑ j ∈ Sᶜ, ∑ k ∈ Sᶜ, θ j * Q j k * θ k) := by
  classical
  rw [qf_eq_sum, qf_eq_sum, ← sum_add_distrib]
  have hterm : ∀ j k, reflS S θ j * Q j k * reflS S θ k + θ j * Q j k * θ k =
      if j ∈ S then (if k ∈ S then 2 * (θ j * Q j k * θ k) else 0)
      else (if k ∈ S then 0 else 2 * (θ j * Q j k * θ k)) := fun j k => by
    unfold reflS; split_ifs <;> ring
  simp only [← sum_add_distrib, hterm]
  have hS : ∀ F : Fin m → ℝ, ∑ j ∈ S, F j = ∑ j, if j ∈ S then F j else 0 := fun F => by
    rw [← sum_filter]; congr 1; ext j; simp
  have hSc : ∀ F : Fin m → ℝ, ∑ j ∈ Sᶜ, F j = ∑ j, if j ∈ S then 0 else F j := fun F => by
    rw [sum_ite, sum_const_zero, zero_add]; congr 1; ext j; simp
  rw [hS, hSc, mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S
  · simp only [hj, if_true, add_zero, mul_zero]
    rw [hS, mul_sum]
    exact sum_congr rfl fun k _ => by split_ifs <;> ring
  · simp only [hj, if_false, zero_add, mul_zero]
    rw [hSc, mul_sum]
    exact sum_congr rfl fun k _ => by split_ifs <;> ring

/-- The weight from `j` into `S`. -/
noncomputable def Dw (G : Host m) (β : Fin m → ℝ) (S : Finset (Fin m)) (j : Fin m) : ℝ :=
  ∑ l ∈ S, if G.adj j l = true then lam β j l * (1 - lam β j l) else 0

theorem Qw_ec (G : Host m) (β : Fin m → ℝ) (S : Finset (Fin m)) (a b : Fin (Sᶜ).card) :
    Qw G β (ec S a) (ec S b) = Qw (induceHost G (ec S)) (β ∘ ec S) a b + if a = b then Dw G β S (ec S a) else 0 := by
  by_cases hab : a = b
  · subst hab
    simp only [Qw, if_true]
    rw [sum_filter, sum_filter, ← sum_add_sum_compl S, sum_compl_eq, Dw, add_comm]
    rfl
  · have hne : ec S a ≠ ec S b := fun h => hab (ec_injective S h)
    simp only [Qw, hne, hab, if_false, add_zero]
    rfl

/-- The `Sᶜ × Sᶜ` block of `θᵀQθ` is the form of the restricted host plus the weights into `S`. -/
theorem sum_compl_Qw (G : Host m) (β : Fin m → ℝ) (S : Finset (Fin m)) (θ : Fin m → ℝ) :
    ∑ j ∈ Sᶜ, ∑ k ∈ Sᶜ, θ j * Qw G β j k * θ k =
      GaussAux.qf (Qw (induceHost G (ec S)) (β ∘ ec S)) (fun a => θ (ec S a)) +
        ∑ a, Dw G β S (ec S a) * θ (ec S a) ^ 2 := by
  rw [sum_compl_eq, qf_eq_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_compl_eq]
  simp only [Qw_ec, mul_add, add_mul, sum_add_distrib, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq,
    mem_univ, if_true]
  ring

/-- The `S × S` block of `θᵀQθ` is at most `R Σ_{j∈S} θ_j²` if the row sums of `|Q|` are `≤ R`. -/
theorem sum_S_le {Q : Matrix (Fin m) (Fin m) ℝ} (hsymm : ∀ j k, Q j k = Q k j) {R : ℝ}
    (hrow : ∀ j, ∑ k, |Q j k| ≤ R) (S : Finset (Fin m)) (θ : Fin m → ℝ) :
    ∑ j ∈ S, ∑ k ∈ S, θ j * Q j k * θ k ≤ R * ∑ j ∈ S, θ j ^ 2 := by
  have h1 : ∀ j k, θ j * Q j k * θ k ≤ |Q j k| * (θ j ^ 2 + θ k ^ 2) / 2 := fun j k => by
    have : θ j * Q j k * θ k ≤ |Q j k| * |θ j * θ k| := by
      calc θ j * Q j k * θ k = Q j k * (θ j * θ k) := by ring
        _ ≤ |Q j k * (θ j * θ k)| := le_abs_self _
        _ = |Q j k| * |θ j * θ k| := abs_mul _ _
    have h2 : |θ j * θ k| ≤ (θ j ^ 2 + θ k ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|θ j| - |θ k|), sq_abs (θ j), sq_abs (θ k)]
    nlinarith [abs_nonneg (Q j k)]
  have hsw : ∑ j ∈ S, ∑ k ∈ S, |Q j k| * θ k ^ 2 / 2 = ∑ j ∈ S, ∑ k ∈ S, |Q j k| * θ j ^ 2 / 2 := by
    rw [sum_comm]; exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [hsymm]
  calc ∑ j ∈ S, ∑ k ∈ S, θ j * Q j k * θ k ≤ ∑ j ∈ S, ∑ k ∈ S, |Q j k| * (θ j ^ 2 + θ k ^ 2) / 2 :=
        sum_le_sum fun j _ => sum_le_sum fun k _ => h1 j k
    _ = ∑ j ∈ S, ∑ k ∈ S, |Q j k| * θ j ^ 2 / 2 + ∑ j ∈ S, ∑ k ∈ S, |Q j k| * θ k ^ 2 / 2 := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
    _ = ∑ j ∈ S, (∑ k ∈ S, |Q j k|) * θ j ^ 2 := by
        rw [hsw, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [← sum_add_distrib, sum_mul]; exact sum_congr rfl fun k _ => by ring
    _ ≤ ∑ j ∈ S, R * θ j ^ 2 := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        ((sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => abs_nonneg _).trans (hrow j)) (sq_nonneg _)
    _ = R * ∑ j ∈ S, θ j ^ 2 := by rw [mul_sum]

theorem exp_add_exp_ge (a b : ℝ) : 2 * Real.exp (-((a + b) / 2) / 2) ≤ Real.exp (-a / 2) + Real.exp (-b / 2) := by
  have hu : Real.exp (-a / 2) = Real.exp (-a / 4) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hv : Real.exp (-b / 2) = Real.exp (-b / 4) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have huv : Real.exp (-((a + b) / 2) / 2) = Real.exp (-a / 4) * Real.exp (-b / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hu, hv, huv]
  nlinarith [sq_nonneg (Real.exp (-a / 4) - Real.exp (-b / 4))]

/-- **Gaussian comparison** (in place of [IM]'s determinant estimate in Lemma `thirdcut`): restricting to `Sᶜ` costs
at most `e^{(w_hi/w_lo)|S|} (R/2π)^{|S|/2}`, `R = 2 w_hi m` (a bound on the row sums of `|Q|`). -/
theorem gauss_compare {G : Host m} {β : Fin m → ℝ} {wlo whi : ℝ} (hG : G.IsNearComplete 2) (hwlo : 0 < wlo)
    (hw : ∀ j k, wlo ≤ lam β j k * (1 - lam β j k) ∧ lam β j k * (1 - lam β j k) ≤ whi)
    (S : Finset (Fin m)) (hN : 12 ≤ (Sᶜ).card) :
    ∫ φ, GaussAux.gw (Qw (induceHost G (ec S)) (β ∘ ec S)) φ ≤
      Real.exp (whi / wlo * S.card) * Real.sqrt (2 * whi * m / (2 * Real.pi)) ^ S.card *
        ∫ θ, GaussAux.gw (Qw G β) θ := by
  classical
  set N := (Sᶜ).card with hNdef
  set s := S.card with hsdef
  set Q := Qw G β with hQ
  set Q' := Qw (induceHost G (ec S)) (β ∘ ec S) with hQ'
  have hNm : N ≤ m := (card_le_univ _).trans (by simp)
  have hm7 : 7 ≤ m := by omega
  have hmpos : 0 < m := by omega
  have hwhi : 0 < whi := hwlo.trans_le ((hw ⟨0, hmpos⟩ ⟨0, hmpos⟩).1.trans (hw _ _).2)
  have hG'nc := induce_nearComplete G hG (ec_strictMono S)
  have hQpd : Q.PosDef := Qw_posDef G β hm7 hG
  have hQ'pd : Q'.PosDef := Qw_posDef _ _ (by omega) hG'nc
  set R := 2 * whi * m with hR
  have hmr : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hRpos : 0 < R := by positivity
  have hNr : (12 : ℝ) ≤ N := by exact_mod_cast hN
  set μ' := wlo * ((N : ℝ) - 6) with hμ'
  have hμ'pos : 0 < μ' := mul_pos hwlo (by linarith)
  set δ := s * whi / μ' with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hsymm : ∀ j k, Q j k = Q k j := fun j k => by
    have := (Qw_symm G β).apply j k
    simpa using this.symm
  have hrow : ∀ j, ∑ k, |Q j k| ≤ R := fun j => by
    rw [← Finset.add_sum_erase _ _ (mem_univ j)]
    have hjj : |Q j j| ≤ whi * m := by
      have hpos : 0 ≤ Q j j := by
        simp only [hQ, Qw, ↓reduceIte]
        exact sum_nonneg fun l _ => mul_nonneg (lam_mem β j l).1.le (by linarith [(lam_mem β j l).2])
      rw [abs_of_nonneg hpos]
      simp only [hQ, Qw, ↓reduceIte]
      calc _ ≤ ∑ _l ∈ univ.filter (fun l => G.adj j l = true), whi := sum_le_sum fun l _ => (hw j l).2
        _ ≤ ∑ _l : Fin m, whi := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hwhi.le
        _ = whi * m := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hoff : ∑ k ∈ univ.erase j, |Q j k| ≤ whi * m := by
      calc ∑ k ∈ univ.erase j, |Q j k| ≤ ∑ _k ∈ univ.erase j, whi := sum_le_sum fun k hk => by
            have hjk : j ≠ k := Ne.symm (ne_of_mem_erase hk)
            simp only [hQ, Qw, hjk, ↓reduceIte]
            split_ifs
            · rw [abs_of_pos (mul_pos (lam_mem β j k).1 (by linarith [(lam_mem β j k).2]))]
              exact (hw j k).2
            · simp only [abs_zero]; exact hwhi.le
        _ ≤ ∑ _k : Fin m, whi := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => hwhi.le
        _ = whi * m := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hR]; linarith
  -- the pointwise bound on the block-diagonal part
  have hA : ∀ θ : Fin m → ℝ, ∑ j ∈ S, ∑ k ∈ S, θ j * Q j k * θ k + ∑ j ∈ Sᶜ, ∑ k ∈ Sᶜ, θ j * Q j k * θ k ≤
      R * ∑ j ∈ S, θ j ^ 2 + (1 + δ) * GaussAux.qf Q' (fun a => θ (ec S a)) := fun θ => by
    have h1 := sum_S_le hsymm hrow S θ
    rw [sum_compl_Qw G β S θ]
    have hquad := Qw_quad_ge (induceHost G (ec S)) (β ∘ ec S) (by omega) hG'nc hwlo.le (fun a b => (hw _ _).1)
      (fun a => θ (ec S a))
    have hqf : GaussAux.qf Q' (fun a => θ (ec S a)) = ∑ a, θ (ec S a) * (Q' *ᵥ fun a => θ (ec S a)) a := rfl
    have hDle : ∀ a, Dw G β S (ec S a) ≤ s * whi := fun a => by
      unfold Dw
      calc _ ≤ ∑ _l ∈ S, whi := sum_le_sum fun l _ => by
            split_ifs
            · exact (hw _ _).2
            · exact hwhi.le
        _ = s * whi := by rw [sum_const, nsmul_eq_mul]
    have hD : ∑ a, Dw G β S (ec S a) * θ (ec S a) ^ 2 ≤ δ * GaussAux.qf Q' (fun a => θ (ec S a)) := by
      calc ∑ a, Dw G β S (ec S a) * θ (ec S a) ^ 2 ≤ ∑ a, s * whi * θ (ec S a) ^ 2 :=
            sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hDle a) (sq_nonneg _)
        _ = s * whi / μ' * (μ' * ∑ a, θ (ec S a) ^ 2) := by rw [← mul_sum]; field_simp
        _ ≤ δ * GaussAux.qf Q' (fun a => θ (ec S a)) := by
            rw [hqf]; exact mul_le_mul_of_nonneg_left hquad (by positivity)
    rw [add_mul, one_mul]
    linarith
  -- the weight `W`
  obtain ⟨W, hW⟩ : ∃ W : (Fin m → ℝ) → ℝ, W = fun θ => (∏ i : {i : Fin m // ¬ i ∉ S}, Real.exp (-(R * θ i ^ 2) / 2)) *
    GaussAux.gw ((1 + δ) • Q') (fun a => θ (ec S a)) := ⟨_, rfl⟩
  have hgw0 : ∀ θ, 0 ≤ GaussAux.gw Q θ := fun θ => (Real.exp_pos _).le
  have hsubS : ∀ θ : Fin m → ℝ, ∑ i : {i : Fin m // ¬ i ∉ S}, θ i ^ 2 = ∑ j ∈ S, θ j ^ 2 := fun θ => by
    rw [Finset.sum_subtype (p := fun i => ¬ i ∉ S) S (fun x => by simp)]
  have hWle : ∀ θ, W θ ≤ Real.exp (-((∑ j ∈ S, ∑ k ∈ S, θ j * Q j k * θ k +
      ∑ j ∈ Sᶜ, ∑ k ∈ Sᶜ, θ j * Q j k * θ k)) / 2) := fun θ => by
    have e : W θ = Real.exp (-(R * ∑ j ∈ S, θ j ^ 2 + (1 + δ) * GaussAux.qf Q' (fun a => θ (ec S a))) / 2) := by
      rw [hW]
      show (∏ i : {i : Fin m // ¬ i ∉ S}, Real.exp (-(R * θ i ^ 2) / 2)) *
        Real.exp (-(GaussAux.qf ((1 + δ) • Q') (fun a => θ (ec S a))) / 2) = _
      rw [← Real.exp_sum, ← Real.exp_add, ← hsubS]
      congr 1
      have hq : GaussAux.qf ((1 + δ) • Q') (fun a => θ (ec S a)) = (1 + δ) * GaussAux.qf Q' (fun a => θ (ec S a)) := by
        unfold GaussAux.qf; rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      rw [hq, ← sum_div, sum_neg_distrib, mul_sum]
      ring
    rw [e, Real.exp_le_exp]
    have := hA θ
    linarith
  have hpt : ∀ θ, 2 * W θ ≤ GaussAux.gw Q θ + GaussAux.gw Q (reflS S θ) := fun θ => by
    have hsum := qf_reflS_add S Q θ
    have h := exp_add_exp_ge (GaussAux.qf Q θ) (GaussAux.qf Q (reflS S θ))
    simp only [GaussAux.gw]
    have e : (GaussAux.qf Q θ + GaussAux.qf Q (reflS S θ)) / 2 =
        ∑ j ∈ S, ∑ k ∈ S, θ j * Q j k * θ k + ∑ j ∈ Sᶜ, ∑ k ∈ Sᶜ, θ j * Q j k * θ k := by linarith
    rw [e] at h
    linarith [hWle θ]
  -- integrate
  have hgwm : Measurable fun θ => ENNReal.ofReal (GaussAux.gw Q θ) :=
    ENNReal.measurable_ofReal.comp (GaussAux.continuous_gw Q).measurable
  have hrefl := (measurePreserving_reflS S).lintegral_comp hgwm
  have hWm : Measurable fun θ => ENNReal.ofReal (W θ) := by
    have hP : Measurable fun θ : Fin m → ℝ => ∏ i : {i : Fin m // ¬ i ∉ S}, Real.exp (-(R * θ i ^ 2) / 2) :=
      Finset.measurable_prod _ fun i _ => by fun_prop
    have hG : Measurable fun θ : Fin m → ℝ => GaussAux.gw ((1 + δ) • Q') (fun a => θ (ec S a)) :=
      (GaussAux.continuous_gw _).measurable.comp (measurable_pi_iff.mpr fun a => measurable_pi_apply _)
    have e : (fun θ => ENNReal.ofReal (W θ)) = fun θ => ENNReal.ofReal
        ((∏ i : {i : Fin m // ¬ i ∉ S}, Real.exp (-(R * θ i ^ 2) / 2)) *
          GaussAux.gw ((1 + δ) • Q') (fun a => θ (ec S a))) := by rw [hW]
    rw [e]
    exact ENNReal.measurable_ofReal.comp (hP.mul hG)
  have hlin : 2 * ∫⁻ θ, ENNReal.ofReal (W θ) ≤ 2 * ∫⁻ θ, ENNReal.ofReal (GaussAux.gw Q θ) := by
    calc 2 * ∫⁻ θ, ENNReal.ofReal (W θ) = ∫⁻ θ, ENNReal.ofReal (2 * W θ) := by
          rw [← lintegral_const_mul _ hWm]
          refine lintegral_congr fun θ => ?_
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ ≤ ∫⁻ θ, (ENNReal.ofReal (GaussAux.gw Q θ) + ENNReal.ofReal (GaussAux.gw Q (reflS S θ))) := by
          refine lintegral_mono fun θ => ?_
          rw [← ENNReal.ofReal_add (hgw0 θ) (hgw0 _)]
          exact ENNReal.ofReal_le_ofReal (hpt θ)
      _ = 2 * ∫⁻ θ, ENNReal.ofReal (GaussAux.gw Q θ) := by
          rw [lintegral_add_left hgwm, hrefl, two_mul]
  have hlin' : ∫⁻ θ, ENNReal.ofReal (W θ) ≤ ∫⁻ θ, ENNReal.ofReal (GaussAux.gw Q θ) :=
    (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 hlin
  -- the two factors
  have hf1 : ∫⁻ x : {i : Fin m // ¬ i ∉ S} → ℝ, ENNReal.ofReal (∏ i, Real.exp (-(R * x i ^ 2) / 2)) =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi / R) ^ s) := by
    have hint : Integrable fun x : {i : Fin m // ¬ i ∉ S} → ℝ => ∏ i, Real.exp (-(R * x i ^ 2) / 2) :=
      Integrable.fintype_prod (f := fun _ t => Real.exp (-(R * t ^ 2) / 2)) fun _ =>
        integrable_gauss1 hRpos
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => by positivity),
      integral_fintype_prod_volume_eq_prod (fun _ t => Real.exp (-(R * t ^ 2) / 2)), prod_const]
    have hcard : Fintype.card {i : Fin m // ¬ i ∉ S} = s := by
      rw [Fintype.card_subtype]; congr 1; ext x; simp
    have h1d : ∫ t : ℝ, Real.exp (-(R * t ^ 2) / 2) = Real.sqrt (2 * Real.pi / R) := by
      have := integral_gaussian (R / 2)
      have e : (fun t : ℝ => Real.exp (-(R * t ^ 2) / 2)) = fun t => Real.exp (-(R / 2) * t ^ 2) := by
        funext t; congr 1; ring
      rw [e, this]; congr 1; field_simp
    rw [card_univ, hcard, h1d]
  have hf2 : ∫⁻ φ : Fin N → ℝ, ENNReal.ofReal (GaussAux.gw ((1 + δ) • Q') φ) =
      ENNReal.ofReal (((1 + δ) ^ N) ^ (-(1 : ℝ) / 2) * ∫ φ, GaussAux.gw Q' φ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gw (hQ'pd.smul (by positivity)))
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le), integral_gw_smul hQ'pd (by positivity)]
  have hsplit : ∫⁻ θ, ENNReal.ofReal (W θ) = ENNReal.ofReal (Real.sqrt (2 * Real.pi / R) ^ s) *
      ENNReal.ofReal (((1 + δ) ^ N) ^ (-(1 : ℝ) / 2) * ∫ φ, GaussAux.gw Q' φ) := by
    rw [← hf1, ← hf2]
    have e : ∀ θ : Fin m → ℝ, ENNReal.ofReal (W θ) =
        ENNReal.ofReal (∏ i : {i : Fin m // ¬ i ∉ S}, Real.exp (-(R * θ i ^ 2) / 2)) *
          ENNReal.ofReal (GaussAux.gw ((1 + δ) • Q') (fun a => θ (ec S a))) := fun θ => by
      rw [hW]; exact ENNReal.ofReal_mul (prod_nonneg fun i _ => (Real.exp_pos _).le)
    simp_rw [e]
    exact lintegral_split S (fun x => ENNReal.ofReal (∏ i, Real.exp (-(R * x i ^ 2) / 2)))
      (fun φ => ENNReal.ofReal (GaussAux.gw ((1 + δ) • Q') φ))
      (ENNReal.measurable_ofReal.comp (Finset.measurable_prod
        (f := fun i (x : {i : Fin m // ¬ i ∉ S} → ℝ) => Real.exp (-(R * x i ^ 2) / 2)) univ fun i _ => by fun_prop))
      (ENNReal.measurable_ofReal.comp (GaussAux.continuous_gw _).measurable)
  have hreal : Real.sqrt (2 * Real.pi / R) ^ s * (((1 + δ) ^ N) ^ (-(1 : ℝ) / 2) * ∫ φ, GaussAux.gw Q' φ) ≤
      ∫ θ, GaussAux.gw Q θ := by
    have hI : 0 ≤ ∫ θ, GaussAux.gw Q θ := integral_nonneg fun x => (Real.exp_pos _).le
    rw [← ENNReal.ofReal_le_ofReal_iff hI, ENNReal.ofReal_mul (by positivity), ← hsplit,
      ofReal_integral_eq_lintegral_ofReal (integrable_gw hQpd) (Filter.Eventually.of_forall fun x =>
        (Real.exp_pos _).le)]
    exact hlin'
  -- conclude
  have hpow : 0 < ((1 + δ) ^ N) ^ (-(1 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hsq : 0 < Real.sqrt (2 * Real.pi / R) := Real.sqrt_pos.2 (by positivity)
  have hinv : ((1 + δ) ^ N) ^ ((1 : ℝ) / 2) ≤ Real.exp (whi / wlo * s) := by
    have h1 : ((1 + δ) ^ N) ^ ((1 : ℝ) / 2) ≤ (Real.exp δ ^ N) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp δ]) N)
        (by norm_num)
    have h2 : (Real.exp δ ^ N) ^ ((1 : ℝ) / 2) = Real.exp (δ * N / 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_mul]; congr 1; ring
    have h3 : δ * N / 2 ≤ whi / wlo * s := by
      rw [hδ, hμ']
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have hN6 : (0 : ℝ) < N - 6 := by linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hwlo hN6)]
      have : (N : ℝ) ≤ 2 * (N - 6) := by linarith
      have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
      calc s * whi * N ≤ s * whi * (2 * (N - 6)) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = whi / wlo * s * 2 * (wlo * (N - 6)) := by field_simp
    exact h1.trans (h2 ▸ Real.exp_le_exp.2 h3)
  have hsq' : Real.sqrt (2 * whi * m / (2 * Real.pi)) = (Real.sqrt (2 * Real.pi / R))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  have hpinv : (((1 + δ) ^ N) ^ (-(1 : ℝ) / 2))⁻¹ = ((1 + δ) ^ N) ^ ((1 : ℝ) / 2) := by
    rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity), inv_inv]
  have hI' : ∫ φ, GaussAux.gw Q' φ ≤
      (Real.sqrt (2 * Real.pi / R) ^ s * ((1 + δ) ^ N) ^ (-(1 : ℝ) / 2))⁻¹ * ∫ θ, GaussAux.gw Q θ := by
    rw [le_inv_mul_iff₀ (by positivity), mul_assoc]; exact hreal
  have hI0 : 0 ≤ ∫ θ, GaussAux.gw Q θ := integral_nonneg fun x => (Real.exp_pos _).le
  refine hI'.trans ?_
  rw [mul_inv, hpinv, hsq', inv_pow]
  have : (Real.sqrt (2 * Real.pi / R) ^ s)⁻¹ * ((1 + δ) ^ N) ^ ((1 : ℝ) / 2) * ∫ θ, GaussAux.gw Q θ ≤
      (Real.sqrt (2 * Real.pi / R) ^ s)⁻¹ * Real.exp (whi / wlo * s) * ∫ θ, GaussAux.gw Q θ := by gcongr
  linarith

end MainAux

end RegularSampling.IM
