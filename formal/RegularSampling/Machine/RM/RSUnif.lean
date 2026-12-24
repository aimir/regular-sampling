/-
  M5, random LOOP components: a uniform index below `D`.

  Same layout and structure as the Bernoulli coin (`RSBern`), with variable 0 unused (zero): rounds draw `size D`
  bits `u` until `u < D`, and the result is `u`. `unifRS_impl`: it implements its twin `unifTwin D`, a rejection loop
  with declared work `(size D + 1)^e` per round, whose law is uniform on `[0, D)` (`unifTwin_dist`).
-/
import RegularSampling.Machine.RM.RSBern

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

namespace Comp

/-- If u < D: result := u, flag := 0; else flag := 1. Then clear u, pw. -/
def unifPost : LS 9 :=
  .seq (.ite (.bin .lt (.var 6) (.var 1)) (.seq (.assign 3 (.var 6)) (.assign 2 (.const 0))) (.assign 2 (.const 1)))
    (.seq (.assign 6 (.const 0)) (.assign 7 (.const 0)))

def unifRound : RS 9 := .seq (.det bernSetup) (.seq (bitsRS.rename fBits) (.det unifPost))

/-- **A uniform index below `D`.** -/
def unifRS : RS 9 :=
  .seq (.det bernPre) (.seq (sizeRS.rename fSize) (.seq (.loop (.var 2) unifRound) (.det (.assign 4 (.const 0)))))

def unifTwinRound (D : ℕ) : Rand (Option ℕ) :=
  .bind (.work 1 (Nat.size D)) fun _ => .bind (bits (Nat.size D)) fun u => .pure (if u < D then some u else none)

/-- **The twin** of the uniform index. -/
def unifTwin (D : ℕ) : Rand ℕ := Rand.loop (unifTwinRound D)

def unifX (D r : ℕ) : Fin 9 → ℕ := ![0, D, 0, r, Nat.size D, 0, 0, 0, 0]

def unifOut (D r : ℕ) : Fin 9 → ℕ := ![0, D, 0, r, 0, 0, 0, 0, 0]

theorem exec_unifPost (D r : ℕ) :
    unifPost.exec (bernS2 0 D r) = if r < D then unifX D r else bernE 0 D := by
  funext j
  by_cases h : r < D
  · rw [if_pos h]; fin_cases j <;> simp [unifPost, LS.exec, LE.eval, BOp.f, unifX, bernS2, h]
  · rw [if_neg h]; fin_cases j <;> simp [unifPost, LS.exec, LE.eval, BOp.f, bernE, bernS2, h]

theorem exec_unifFin (D r : ℕ) : (LS.assign 4 (.const 0)).exec (unifX D r) = unifOut D r := by
  funext j; fin_cases j <;> simp [LS.exec, LE.eval, unifX, unifOut]

/-! ### Law -/

theorem law_unifRound (k b₀ D : ℕ) {e : ℕ} (G : (Fin 9 → ℕ) → ℝ≥0∞) :
    ∑' σ', (unifRound.den k b₀ (bernE 0 D)).dist σ' * G σ' =
      ∑' r, (bits (Nat.size D)).dist r * G (if r < D then unifX D r else bernE 0 D) := by
  rw [unifRound, RS.den, tsum_bind, RS.den, tsum_work, tsum_rpure, exec_bernSetup, RS.den, tsum_bind]
  rw [(bernBits_law k b₀ 0 D (e := e)).1]
  refine tsum_congr fun r => ?_
  congr 1
  rw [RS.den, tsum_work, tsum_rpure, exec_unifPost]

theorem law_unifTwinBody (D : ℕ) (G : (Fin 9 → ℕ) → ℝ≥0∞) :
    ∑' x, (loopBody (unifTwinRound D)).dist x * G (Sum.elim (fun _ => bernE 0 D) (unifX D) x) =
      ∑' r, (bits (Nat.size D)).dist r * G (if r < D then unifX D r else bernE 0 D) := by
  rw [loopBody, tsum_bind, unifTwinRound, tsum_work, tsum_bind]
  refine tsum_congr fun r => ?_
  rw [tsum_rpure, tsum_rpure]
  congr 1
  split_ifs <;> rfl

theorem unifStep_law (k b₀ D : ℕ) {e : ℕ} :
    Impl (Rand.bind (unifRound.den k b₀ (bernE 0 D)) fun σ' => Rand.bind (Rand.work (condC k b₀ (.var 2) σ') 0)
      fun _ => Rand.pure σ') (loopBody (unifTwinRound D)) (Sum.elim (fun _ => bernE 0 D) (unifX D)) ⊤ e := by
  refine Impl.top_of_law fun G => ?_
  rw [tsum_bind]
  simp_rw [tsum_work, tsum_rpure]
  rw [law_unifRound k b₀ D (e := e), law_unifTwinBody]

theorem unifX_two (D r : ℕ) : (LE.var 2 : LE 9).eval (unifX D r) = 0 := by simp [LE.eval, unifX]

theorem unifLoop_law (k b₀ D : ℕ) {e : ℕ} :
    Impl (Rand.iter (bernE 0 D) (loopBodyD k b₀ (.var 2) (unifRound.den k b₀))) (unifTwin D) (unifX D) ⊤ e := by
  have h := RS.impl_loop (e := e) k b₀ (.var 2) unifRound (fun _ => loopBody (unifTwinRound D))
    (fun _ => bernE 0 D) (unifX D) (fun _ => ()) (fun _ => rfl) (fun σ => σ 3)
    (fun r => by simp [unifX]) (fun _ => bernE_two 0 D) (unifX_two D) ⊤ ⊤ ⊤
    (fun _ => unifStep_law k b₀ D) (fun _ => by simp [ENNReal.top_mul]) (fun _ => le_top)
    (fun _ => by
      rw [loopBody, cost_bind, unifTwinRound, cost_bind, cost_work]
      refine le_trans ?_ le_self_add
      refine le_trans ?_ le_self_add
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)) ()
  refine Impl.top_of_law fun G => ?_
  rw [h.1 G]
  rfl

/-- **The uniform index implements its twin** (law). -/
theorem unifRS_law (k b₀ D : ℕ) {e : ℕ} :
    Impl (unifRS.den k b₀ (bernIn 0 D)) (unifTwin D) (unifOut D) ⊤ e := by
  refine Impl.top_of_law fun G => ?_
  rw [unifRS, RS.den, tsum_bind, RS.den, tsum_work, tsum_rpure, exec_bernPre, RS.den, tsum_bind]
  rw [(RS.den_rename fSize_inj k e sizeRS b₀ _).1, bernPre_comp, sizeRS_law, merge_size, zero_add]
  rw [RS.den, tsum_bind, RS.den, tsum_work]
  have : (![0, D, 1, 0, Nat.size D, 0, 0, 0, 0] : Fin 9 → ℕ) = bernE 0 D := rfl
  rw [this, (unifLoop_law k b₀ D (e := e)).1]
  refine tsum_congr fun b => ?_
  rw [RS.den, tsum_work, tsum_rpure, exec_unifFin]

/-! ### Cost -/

theorem unifPost_straight : unifPost.Straight := by simp [unifPost, LS.Straight]

theorem unifPost_steps (σ : Fin 9 → ℕ) : unifPost.steps σ ≤ 23 := by
  simp only [unifPost, LS.steps, LE.steps]
  split_ifs <;> simp [LS.steps, LE.steps]

theorem unifPost_bm (M : ℕ) : unifPost.bm M ≤ M + 1 := by
  simp only [unifPost, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, Nat.size_zero, Nat.size_one]; omega

theorem unifRound_cost (k b₀ D : ℕ) :
    (Rand.bind (unifRound.den k b₀ (bernE 0 D)) fun σ' => Rand.bind (Rand.work (condC k b₀ (.var 2) σ') 0)
      fun _ => Rand.pure σ').cost 0 ≤ ((Nat.size D + 40) * bitsC k (max b₀ (2 * Nat.size D + 8)) : ℕ) := by
  have hND : 0 ≤ D := Nat.zero_le D
  set L := Nat.size D with hL
  set B := max b₀ (2 * L + 8) with hB
  have hsuppB : ∀ σ', (unifRound.den k b₀ (bernE 0 D)).dist σ' ≠ 0 →
      σ' = bernE 0 D ∨ ∃ r, r < D ∧ σ' = unifX D r := by
    intro σ' hσ'
    have hl := law_unifRound k b₀ D (e := 0) (fun y => if y = σ' then 1 else 0)
    classical
    rw [tsum_eq_single σ' (fun y hy => by simp [hy]), if_pos rfl, mul_one] at hl
    rw [hl] at hσ'
    obtain ⟨r, hr⟩ : ∃ r, (bits L).dist r * (if (if r < D then unifX D r else bernE 0 D) = σ' then
        (1 : ℝ≥0∞) else 0) ≠ 0 := not_forall.mp (fun hn => hσ' (ENNReal.tsum_eq_zero.mpr hn))
    split_ifs at hr with h1 h2 h2
    · exact Or.inr ⟨r, h1, h2.symm⟩
    · simp at hr
    · exact Or.inl h2.symm
    · simp at hr
  have hcondB : ∀ σ', (σ' = bernE 0 D ∨ ∃ r, r < D ∧ σ' = unifX D r) →
      (condC k b₀ (.var 2 : LE 9) σ' : ℝ≥0∞) ≤ 3 * opc k B := by
    intro σ' h
    have hm : msz σ' ≤ L + 1 := by
      rcases h with rfl | ⟨r, hr, rfl⟩
      · exact msz_bern_le hND _ (fun j => by fin_cases j <;> simp [bernE, hND])
      · exact msz_bern_le hND _ (fun j => by fin_cases j <;> simp [unifX, hr.le])
    unfold condC
    simp only [LE.steps]
    exact_mod_cast Nat.mul_le_mul_left 3 (opc_mono' (by simp only [bitsE, LE.mb, hB]; omega))
  rw [cost_bind]
  have hsum : ∑' σ', (unifRound.den k b₀ (bernE 0 D)).dist σ' *
      (Rand.bind (Rand.work (condC k b₀ (.var 2) σ') 0) fun _ => Rand.pure σ').cost 0 ≤ 3 * opc k B := by
    refine tsum_le_of_supp' _ _ _ fun σ' hσ' => ?_
    rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_pure]
    simp only [zero_add, pow_zero, mul_one, add_zero]
    exact hcondB σ' (hsuppB σ' hσ')
  -- the round itself
  have hS1 : bernSetup.exec (bernE 0 D) = ![0, D, 1, 0, L, L, 0, 1, 0] := exec_bernSetup 0 D
  have hround : (unifRound.den k b₀ (bernE 0 D)).cost 0 ≤
      (12 * opc k B : ℕ) + (((L + 2) * bitsC k B : ℕ) + (23 * opc k B : ℕ)) := by
    rw [unifRound]
    refine (RS.cost_seq_le k b₀ _ _ _ (C := ((L + 2) * bitsC k B : ℕ) + (23 * opc k B : ℕ))
      fun σ1 hσ1 => ?_).trans (add_le_add ?_ le_rfl)
    · rw [RS.dist_det _ _ _ _ _ hσ1, hS1]
      refine (RS.cost_seq_le k b₀ _ _ _ (C := ((23 * opc k B : ℕ) : ℝ≥0∞)) fun σ2 hσ2 => ?_).trans
        (add_le_add ?_ le_rfl)
      · obtain ⟨r, hr, rfl⟩ := (bernBits_law k b₀ 0 D (e := 0)).supp hσ2
        have hrL : r < 2 ^ L := by
          by_contra hc; rw [bits_dist, if_neg hc] at hr; exact hr rfl
        rw [RS.cost_det]
        have hsz : ∀ j, Nat.size (bernS2 0 D r j) ≤ L + 1 := fun j =>
          (size_le_msz _ j).trans (msz_bern_le hND _ (fun j => by fin_cases j <;> simp [bernS2, hND, ← hL, hrL]))
        have h1 := bitsS_le_of_straight (b₀ := b₀) unifPost unifPost_straight _ hsz
        have h2 := unifPost_bm (L + 1)
        have h3 := unifPost_steps (bernS2 0 D r)
        exact_mod_cast Nat.mul_le_mul h3 (opc_mono' (by omega))
      · have hc := (RS.den_rename fBits_inj k 0 bitsRS b₀ ![0, D, 1, 0, L, L, 0, 1, 0]).2
        rw [zero_add, bernSetup_comp] at hc
        refine hc.trans ((bitsRS_cost k _ L).trans ?_)
        have hout : mszOut fBits (![0, D, 1, 0, L, L, 0, 1, 0] : Fin 9 → ℕ) ≤ L + 1 :=
          (mszOut_le_msz _).trans (msz_bern_le hND _ (fun j => by fin_cases j <;> simp [hND, hL]))
        exact_mod_cast Nat.mul_le_mul_left _ (bitsC_mono (by omega))
    · rw [RS.cost_det, bernSetup_steps]
      have hsz : ∀ j, Nat.size (bernE 0 D j) ≤ L + 1 := fun j =>
        (size_le_msz _ j).trans (msz_bern_le hND _ (fun j => by fin_cases j <;> simp [bernE, hND]))
      have h1 := bitsS_le_of_straight (b₀ := b₀) bernSetup bernSetup_straight _ hsz
      have h2 := bernSetup_bm (L + 1)
      exact_mod_cast Nat.mul_le_mul_left 12 (opc_mono' (by omega))
  have hob := opc_le_bitsC k B
  calc (unifRound.den k b₀ (bernE 0 D)).cost 0 + ∑' σ', (unifRound.den k b₀ (bernE 0 D)).dist σ' *
        (Rand.bind (Rand.work (condC k b₀ (.var 2) σ') 0) fun _ => Rand.pure σ').cost 0
      ≤ ((12 * opc k B : ℕ) + (((L + 2) * bitsC k B : ℕ) + (23 * opc k B : ℕ))) + 3 * opc k B :=
        add_le_add hround hsum
    _ ≤ (((L + 40) * bitsC k B : ℕ) : ℝ≥0∞) := by
        have : 12 * opc k B + ((L + 2) * bitsC k B + 23 * opc k B) + 3 * opc k B ≤ (L + 40) * bitsC k B := by
          nlinarith
        exact_mod_cast this


theorem unifTwinRound_cost (D e : ℕ) :
    (unifTwinRound D).cost e = (((Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) + Nat.size D := by
  rw [unifTwinRound, cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_bind, bits_cost]
  simp [cost_pure]

theorem unifBody_cost (D e : ℕ) :
    (loopBody (unifTwinRound D)).cost e = (((Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) + Nat.size D := by
  rw [Rand.loopBody_cost, unifTwinRound_cost]

theorem unifTwin_cost_ge (D e : ℕ) : (((Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) ≤ (unifTwin D).cost e := by
  rw [unifTwin, cost_loop, unifTwinRound_cost]
  calc (((Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) ≤ (((Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) + Nat.size D := le_self_add
    _ = ((((Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) + Nat.size D) * 1 := (mul_one _).symm
    _ ≤ _ := by
        gcongr
        exact ENNReal.one_le_inv.2 tsub_le_self

/-- The twin's rounds only exit with values below `D`. -/
theorem unifBody_out (D r : ℕ) (h : (loopBody (unifTwinRound D)).dist (.inr r) ≠ 0) : r < D := by
  rw [loopBody] at h
  obtain ⟨o, ho, h2⟩ := ACode.dist_bind_ne h
  rw [unifTwinRound] at ho
  obtain ⟨_, -, ho⟩ := ACode.dist_bind_ne ho
  obtain ⟨u, -, ho⟩ := ACode.dist_bind_ne ho
  have ho' : (if u < D then some u else none) = o := by
    by_contra hc; exact ho (dist_pure_ne hc)
  subst ho'
  by_cases hu : u < D
  · simp only [hu, if_true] at h2
    have : (Sum.inr u : Unit ⊕ ℕ) = .inr r := by
      by_contra hc; exact h2 (dist_pure_ne hc)
    cases this; exact hu
  · simp only [hu, if_false] at h2
    exact absurd (dist_pure_ne (by simp)) h2

/-- One round implements one step of the twin, with constant `KR`. -/
theorem unifStep_impl (k b₀ D : ℕ) {e : ℕ} (he : 54 ≤ e) :
    Impl (Rand.bind (unifRound.den k b₀ (bernE 0 D)) fun σ' => Rand.bind (Rand.work (condC k b₀ (.var 2) σ') 0)
      fun _ => Rand.pure σ') (loopBody (unifTwinRound D)) (Sum.elim (fun _ => bernE 0 D) (unifX D))
      (KR k b₀) e := by
  refine Impl.of_top (unifStep_law k b₀ D) ?_
  refine (unifRound_cost k b₀ D).trans ?_
  rw [unifBody_cost]
  have h := (absorb_bitsC k b₀ (Nat.size D)).trans (Nat.mul_le_mul_left _ (pow54_le (Nat.size D) e he))
  calc ((((Nat.size D + 40) * bitsC k (max b₀ (2 * Nat.size D + 8))) : ℕ) : ℝ≥0∞)
      ≤ ((KR k b₀ * (Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) := by exact_mod_cast h
    _ ≤ KR k b₀ * ((((Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) + Nat.size D + 1) := by
        push_cast; gcongr; rw [add_assoc]; exact le_self_add

/-! ### The twin's law and cost -/

theorem unifTwin_none_card (D : ℕ) :
    ((Finset.range (2 ^ Nat.size D)).filter fun u =>
      (if u < D then some u else none) = none).card = 2 ^ Nat.size D - D := by
  rw [← card_range_filter_not_lt]; congr 1; ext u; simp

/-- The law of the twin: uniform on `[0, D)`. -/
theorem unifTwin_dist (D : ℕ) (hD : 0 < D) (r : ℕ) :
    (unifTwin D).dist r = if r < D then (D : ℝ≥0∞)⁻¹ else 0 := by
  have hcN : D ≤ 2 ^ Nat.size D := (Nat.lt_size_self D).le
  rw [unifTwin, unifTwinRound, dist_loop_bits _ _ _ D hD hcN (unifTwin_none_card D)]
  by_cases hr : r < D
  · rw [if_pos hr, show ((Finset.range (2 ^ Nat.size D)).filter fun u =>
        (if u < D then some u else none) = some r) = {r} by
      ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      split_ifs with h
      · simp only [Option.some.injEq]; constructor
        · exact fun h' => h'.2
        · rintro rfl; exact ⟨by omega, rfl⟩
      · simp only [and_false, false_iff]; rintro rfl; exact h hr]
    simp
  · rw [if_neg hr, show ((Finset.range (2 ^ Nat.size D)).filter fun u =>
        (if u < D then some u else none) = some r) = ∅ by
      ext u; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro _; split_ifs with h
      · simp only [Option.some.injEq]; rintro rfl; exact hr h
      · simp]
    simp

theorem unifTwin_supp {D r : ℕ} (hD : 0 < D) (h : (unifTwin D).dist r ≠ 0) : r < D := by
  rw [unifTwin_dist D hD] at h
  by_contra hr; exact h (if_neg hr)

/-- The cost of the twin. -/
theorem unifTwin_cost (D e : ℕ) (hD : 0 < D) :
    (unifTwin D).cost e ≤ ((2 * ((Nat.size D + 1) ^ e + Nat.size D) : ℕ) : ℝ≥0∞) :=
  cost_loop_bits_le e _ _ _ D hD (Nat.lt_size_self D).le (two_pow_size_le hD) (unifTwin_none_card D)

/-- **The uniform index implements its twin.** -/
theorem unifRS_impl (k b₀ D : ℕ) (hD : 0 < D) {e : ℕ} (he : 54 ≤ e) :
    Impl (unifRS.den k b₀ (bernIn 0 D)) (unifTwin D) (unifOut D) (24 * KR k b₀) e := by
  refine Impl.of_top (unifRS_law k b₀ D) ?_
  have hND : 0 ≤ D := Nat.zero_le D
  set L := Nat.size D with hL
  set B := max b₀ (2 * L + 8) with hB
  set T := (unifTwin D).cost e with hT
  have hTge : (((L + 1) ^ e : ℕ) : ℝ≥0∞) ≤ T := unifTwin_cost_ge D e
  have hKL : (((L + 40) * bitsC k B : ℕ) : ℝ≥0∞) ≤ KR k b₀ * T := by
    have h := (absorb_bitsC k b₀ L).trans (Nat.mul_le_mul_left _ (pow54_le L e he))
    calc (((L + 40) * bitsC k B : ℕ) : ℝ≥0∞) ≤ ((KR k b₀ * (L + 1) ^ e : ℕ) : ℝ≥0∞) := by exact_mod_cast h
      _ ≤ KR k b₀ * T := by push_cast; gcongr; exact_mod_cast hTge
  have hob := opc_le_bitsC k B
  have hmszE : ∀ r, r < D → msz (unifX D r) ≤ L + 1 := fun r hr =>
    msz_bern_le hND _ (fun j => by fin_cases j <;> simp [unifX, hr.le])
  have hmszE' : msz (bernE 0 D) ≤ L + 1 := msz_bern_le hND _ (fun j => by fin_cases j <;> simp [bernE, hND])
  -- the loop
  have hloop := RS.loop_cost_le' (e := e) k b₀ (.var 2) unifRound (fun _ => loopBody (unifTwinRound D))
    (fun _ => bernE 0 D) (unifX D) (fun _ => ()) (fun _ => rfl) (fun σ => σ 3)
    (fun r => by simp [unifX]) (fun _ => bernE_two 0 D) (unifX_two D) (KR k b₀) (2 * KR k b₀)
    (2 * opc k B) (fun _ => unifStep_impl k b₀ D he)
    (fun _ => by
      rw [unifBody_cost]
      have h1 : opc k (bitsE b₀ (.var 2 : LE 9) (bernE 0 D)) ≤ opc k B :=
        opc_mono' (by simp only [bitsE, LE.mb, hB]; omega)
      have h2 := (absorb_bitsC k b₀ L).trans (Nat.mul_le_mul_left _ (pow54_le L e he))
      have h3 : 2 * opc k (bitsE b₀ (.var 2 : LE 9) (bernE 0 D)) ≤ 2 * (KR k b₀ * (L + 1) ^ e) := by
        have := Nat.mul_le_mul_left (bitsC k B) (show 1 ≤ L + 40 by omega)
        nlinarith
      calc (2 : ℝ≥0∞) * (opc k (bitsE b₀ (.var 2 : LE 9) (bernE 0 D)) : ℝ≥0∞) ≤
            ((2 * (KR k b₀ * (L + 1) ^ e) : ℕ) : ℝ≥0∞) := by
            exact_mod_cast h3
        _ ≤ 2 * KR k b₀ * ((((L + 1) ^ e : ℕ) : ℝ≥0∞) + L + 1) := by
            push_cast; rw [mul_assoc]; gcongr; rw [add_assoc]; exact le_self_add)
    (fun r => r < D) (fun _ r h => unifBody_out D r h)
    (fun r hr => by
      have : opc k (bitsE b₀ (.var 2 : LE 9) (unifX D r)) ≤ opc k B :=
        opc_mono' (by have := hmszE r hr; simp only [bitsE, LE.mb, hB]; omega)
      exact_mod_cast Nat.mul_le_mul_left 2 this)
    (fun _ => by
      rw [unifBody_cost]
      refine le_trans ?_ le_self_add
      exact_mod_cast Nat.one_le_pow _ _ (by omega)) ()
  have hloopT : (Rand.iter () fun _ => loopBody (unifTwinRound D)).cost e = T := rfl
  rw [hloopT] at hloop
  -- the program
  rw [unifRS]
  refine (RS.cost_seq_le k b₀ _ _ _ (C := ((17 * (L + 2) * opc k B : ℕ) : ℝ≥0∞) + (((3 * opc k B : ℕ) : ℝ≥0∞) +
      (2 * (KR k b₀ + 2 * KR k b₀) * (T + 1) + (2 * opc k B : ℕ)) + (3 * opc k B : ℕ))) fun σ1 hσ1 => ?_).trans ?_
  · rw [RS.dist_det _ _ _ _ _ hσ1, exec_bernPre]
    refine (RS.cost_seq_le k b₀ _ _ _ (C := (((3 * opc k B : ℕ) : ℝ≥0∞) +
        (2 * (KR k b₀ + 2 * KR k b₀) * (T + 1) + (2 * opc k B : ℕ)) + (3 * opc k B : ℕ))) fun σ2 hσ2 => ?_).trans
      (add_le_add ?_ le_rfl)
    · have hσ2' : σ2 = bernE 0 D := (bernSize_pt k b₀ 0 D).dist_ne hσ2
      subst hσ2'
      refine (RS.cost_seq_le k b₀ _ _ _ (C := ((3 * opc k B : ℕ) : ℝ≥0∞)) fun σ3 hσ3 => ?_).trans
        (add_le_add ?_ le_rfl)
      · obtain ⟨r, hr, rfl⟩ := (unifLoop_law k b₀ D (e := 0)).supp (by
          rw [RS.den] at hσ3; rwa [dist_bind_work] at hσ3)
        rw [RS.cost_det]
        have hsz : ∀ j, Nat.size (unifX D r j) ≤ L + 1 := fun j =>
          (size_le_msz _ j).trans (hmszE r (unifTwin_supp hD hr))
        have h1 := bitsS_le_of_straight (b₀ := b₀) (LS.assign 4 (.const 0) : LS 9) (by simp [LS.Straight]) _ hsz
        have h2 : (LS.assign 4 (.const 0) : LS 9).bm (L + 1) = 0 := by simp [LS.bm, LE.bm]
        have h3 : (LS.assign 4 (.const 0) : LS 9).steps (unifX D r) = 3 := by simp [LS.steps, LE.steps]
        rw [h3]
        exact_mod_cast Nat.mul_le_mul_left 3 (opc_mono' (by omega))
      · rw [RS.den, Rand.cost_bind_work]
        simp only [pow_zero, mul_one]
        refine add_le_add ?_ (by push_cast; exact hloop)
        unfold condC
        simp only [LE.steps]
        exact_mod_cast Nat.mul_le_mul_left 3 (opc_mono' (by simp only [bitsE, LE.mb, hB]; omega))
    · have hc := (RS.den_rename fSize_inj k 0 sizeRS b₀ ![0, D, 1, 0, 0, D, 0, 0, 0]).2
      rw [zero_add, bernPre_comp] at hc
      refine hc.trans ((sizeRS_cost k _ D 0).trans ?_)
      have hout : mszOut fSize (![0, D, 1, 0, 0, D, 0, 0, 0] : Fin 9 → ℕ) ≤ L + 1 :=
        (mszOut_le_msz _).trans (msz_bern_le hND _ (fun j => by fin_cases j <;> simp [hND]))
      have : (Nat.size D + 2) * (17 * opc k (max (max b₀ (mszOut fSize (![0, D, 1, 0, 0, D, 0, 0, 0] : Fin 9 → ℕ)))
          (Nat.size D + Nat.size 0 + 6))) ≤ 17 * (L + 2) * opc k B := by
        have := opc_mono' (k := k) (show max (max b₀ (mszOut fSize (![0, D, 1, 0, 0, D, 0, 0, 0] : Fin 9 → ℕ)))
          (Nat.size D + Nat.size 0 + 6) ≤ B by simp only [Nat.size_zero, hB]; omega)
        calc (Nat.size D + 2) * (17 * opc k (max (max b₀ (mszOut fSize (![0, D, 1, 0, 0, D, 0, 0, 0] : Fin 9 → ℕ)))
              (Nat.size D + Nat.size 0 + 6))) ≤ (L + 2) * (17 * opc k B) :=
              Nat.mul_le_mul le_rfl (Nat.mul_le_mul_left 17 this)
          _ = 17 * (L + 2) * opc k B := by ring
      exact_mod_cast this
  · rw [RS.cost_det, bernPre_steps]
    have hsz : ∀ j, Nat.size (bernIn 0 D j) ≤ L + 1 := fun j =>
      (size_le_msz _ j).trans (msz_bern_le hND _ (fun j => by fin_cases j <;> simp [bernIn, hND]))
    have h1 := bitsS_le_of_straight (b₀ := b₀) bernPre bernPre_straight _ hsz
    have h2 := bernPre_bm (L + 1)
    have h3 : opc k (bitsS b₀ bernPre (bernIn 0 D)) ≤ opc k B := opc_mono' (by omega)
    -- sum up
    have h29 : 29 * opc k B ≤ bitsC k B := by unfold bitsC; omega
    have hlin : 9 * opc k B + (17 * (L + 2) * opc k B + (3 * opc k B + 2 * opc k B + 3 * opc k B)) ≤
        (L + 40) * bitsC k B := by
      have h1 : L * (17 * opc k B) ≤ L * bitsC k B := Nat.mul_le_mul_left L (by omega)
      calc 9 * opc k B + (17 * (L + 2) * opc k B + (3 * opc k B + 2 * opc k B + 3 * opc k B))
          = L * (17 * opc k B) + 51 * opc k B := by ring
        _ ≤ L * bitsC k B + 40 * bitsC k B := by omega
        _ = (L + 40) * bitsC k B := by ring
    have hlin' := ((Nat.cast_le (α := ℝ≥0∞)).2 hlin).trans hKL
    calc ((9 * opc k (bitsS b₀ bernPre (bernIn 0 D)) : ℕ) : ℝ≥0∞) + (((17 * (L + 2) * opc k B : ℕ) : ℝ≥0∞) +
          (((3 * opc k B : ℕ) : ℝ≥0∞) + (2 * (KR k b₀ + 2 * KR k b₀) * (T + 1) + (2 * opc k B : ℕ)) +
            (3 * opc k B : ℕ)))
        ≤ (((9 * opc k B + (17 * (L + 2) * opc k B + (3 * opc k B + 2 * opc k B + 3 * opc k B)) : ℕ) : ℝ≥0∞) +
          2 * (KR k b₀ + 2 * KR k b₀) * (T + 1)) := by
          have : ((9 * opc k (bitsS b₀ bernPre (bernIn 0 D)) : ℕ) : ℝ≥0∞) ≤ ((9 * opc k B : ℕ) : ℝ≥0∞) := by
            exact_mod_cast Nat.mul_le_mul_left 9 h3
          calc _ ≤ ((9 * opc k B : ℕ) : ℝ≥0∞) + (((17 * (L + 2) * opc k B : ℕ) : ℝ≥0∞) +
                (((3 * opc k B : ℕ) : ℝ≥0∞) + (2 * (KR k b₀ + 2 * KR k b₀) * (T + 1) + (2 * opc k B : ℕ)) +
                  (3 * opc k B : ℕ))) := by gcongr
            _ = _ := by push_cast; ring
      _ ≤ KR k b₀ * T + 2 * (KR k b₀ + 2 * KR k b₀) * (T + 1) := by
          gcongr
      _ ≤ 24 * KR k b₀ * (T + 1) := by
          have : KR k b₀ * T ≤ KR k b₀ * (T + 1) := by gcongr; exact le_self_add
          calc KR k b₀ * T + 2 * (KR k b₀ + 2 * KR k b₀) * (T + 1) ≤ KR k b₀ * (T + 1) +
                2 * (KR k b₀ + 2 * KR k b₀) * (T + 1) := add_le_add this le_rfl
            _ = 7 * KR k b₀ * (T + 1) := by ring
            _ ≤ 24 * KR k b₀ * (T + 1) := by gcongr; norm_num


/-! ### The uniform index and `Rand.uniform` -/

/-- A law-preserving change of the implemented program through a map, with a cost ratio. -/
theorem Impl.trans_map {α β γ : Type} {p : Rand α} {q : Rand β} {r : Rand γ} {F : β → α} {g : γ → β}
    {K K' : ℝ≥0∞} {e : ℕ} (h : Impl p q F K e)
    (hl : ∀ G : β → ℝ≥0∞, ∑' b, q.dist b * G b = ∑' c, r.dist c * G (g c))
    (hc : q.cost e ≤ K' * (r.cost e + 1)) : Impl p r (F ∘ g) (K * (K' + 1)) e := by
  refine ⟨fun G => by rw [h.1 G, hl (fun b => G (F b))]; rfl, ?_⟩
  calc p.cost 0 ≤ K * (q.cost e + 1) := h.2
    _ ≤ K * (K' * (r.cost e + 1) + 1) := by gcongr
    _ ≤ K * (K' * (r.cost e + 1) + (r.cost e + 1)) := by gcongr; exact le_add_self
    _ = K * (K' + 1) * (r.cost e + 1) := by ring

theorem size_eq_log2 {n : ℕ} (hn : n ≠ 0) : Nat.size n = Nat.log2 n + 1 :=
  le_antisymm (Nat.size_le.2 Nat.lt_log2_self) (Nat.lt_size.2 (Nat.log2_self_le hn))

/-- `Rand.uniform s` costs at least its declared work. -/
theorem uniform_cost_ge {α : Type} (s : Finset α) (e : ℕ) :
    (((Nat.log2 s.card + 1 + 1) ^ e : ℕ) : ℝ≥0∞) ≤ (uniform s).cost e := by
  rw [uniform, cost_loop, Rand.cost_bind_work]
  refine le_trans ?_ (le_mul_of_one_le_right' (ENNReal.one_le_inv.2 tsub_le_self))
  rw [one_mul]
  exact le_self_add

/-- The twin's law is the image of `Rand.uniform s` under an indexing of `s` by `[0, |s|)`. -/
theorem unifTwin_uniform {α : Type} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) (idx : α → ℕ)
    (hmap : ∀ a ∈ s, idx a < s.card) (hinj : Set.InjOn idx s) (G : ℕ → ℝ≥0∞) :
    ∑' r, (unifTwin s.card).dist r * G r = ∑' a, (uniform s).dist a * G (idx a) := by
  have hD : 0 < s.card := Finset.card_pos.2 hs
  simp_rw [unifTwin_dist _ hD, uniform_dist s hs]
  rw [tsum_eq_sum (s := Finset.range s.card) (fun r hr => by
        rw [Finset.mem_range] at hr; rw [if_neg hr, zero_mul]),
    tsum_eq_sum (s := s) (fun a ha => by rw [if_neg ha, zero_mul])]
  have himg : s.image idx = Finset.range s.card := by
    refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
      exact Finset.mem_range.2 (hmap a ha)
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  rw [← himg, Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
  exact Finset.sum_congr rfl fun a ha => by rw [if_pos (hmap a ha), if_pos ha]

/-- **The uniform index implements `Rand.uniform s`**, read through an indexing `idx` of `s` by `[0, |s|)`. -/
theorem unifRS_uniform (k b₀ : ℕ) {α : Type} [DecidableEq α] (s : Finset α) (hs : s.Nonempty) (idx : α → ℕ)
    (hmap : ∀ a ∈ s, idx a < s.card) (hinj : Set.InjOn idx s) {e : ℕ} (he : 54 ≤ e) :
    Impl (unifRS.den k b₀ (bernIn 0 s.card)) (uniform s) (fun a => unifOut s.card (idx a))
      (24 * KR k b₀ * (4 + 1)) e := by
  have hD : 0 < s.card := Finset.card_pos.2 hs
  refine Impl.trans_map (F := unifOut s.card) (g := idx) (unifRS_impl k b₀ s.card hD he)
    (unifTwin_uniform s hs idx hmap hinj) ?_
  refine (unifTwin_cost s.card e hD).trans ?_
  have hg := uniform_cost_ge s e
  rw [← size_eq_log2 hD.ne'] at hg
  have hL : Nat.size s.card ≤ (Nat.size s.card + 1) ^ e := le_trans (by omega) (Nat.le_self_pow (by omega) _)
  calc ((2 * ((Nat.size s.card + 1) ^ e + Nat.size s.card) : ℕ) : ℝ≥0∞)
      ≤ ((4 * (Nat.size s.card + 1) ^ e : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega)
    _ ≤ 4 * ((uniform s).cost e + 1) := by
        push_cast at hg ⊢; gcongr; exact hg.trans le_self_add

end Comp

end

end RM

end RegularSampling
