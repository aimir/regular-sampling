/-
  M5, random LOOP components: a Bernoulli(N/D) coin.

  Variables: 0 `N`, 1 `D`, 2 loop flag, 3 result, 4 `L`, 5–8 the bit drawer (counter, accumulator, power, coin).
  `bernRS` computes `L = size D`, then repeats rounds: draw `L` bits `u`; if `u < D`, the result is `[u < N]` and the
  loop stops. Its law and cost are those of the twin `bernTwin N D` (`bernRS_impl`), a rejection loop with declared
  work `(size D + 1)^e` per round.
-/
import RegularSampling.Machine.RM.RSBits
import RegularSampling.Machine.RM.RSSize
import RegularSampling.Machine.RM.NLoopCost
import RegularSampling.Machine.RM.NPoly

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

namespace Comp

/-! ### The program -/

/-- The bit-length loop on variables 5 (number) and 4 (count). -/
def fSize : Fin 2 → Fin 9 := ![5, 4]

/-- The bit drawer on variables 5–8. -/
def fBits : Fin 4 → Fin 9 := fun i => ⟨i.val + 5, by omega⟩

theorem fSize_inj : Function.Injective fSize := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [fSize]
theorem fBits_inj : Function.Injective fBits := by
  intro i j h; simp only [fBits, Fin.mk.injEq] at h; exact Fin.ext (by omega)

/-- flag := 1; i := D; L := 0. -/
def bernPre : LS 9 := .seq (.assign 2 (.const 1)) (.seq (.assign 5 (.var 1)) (.assign 4 (.const 0)))

/-- i := L; u := 0; pw := 1; b := 0. -/
def bernSetup : LS 9 :=
  .seq (.assign 5 (.var 4)) (.seq (.assign 6 (.const 0)) (.seq (.assign 7 (.const 1)) (.assign 8 (.const 0))))

/-- If u < D: result := [u < N], flag := 0; else flag := 1. Then clear u, pw. -/
def bernPost : LS 9 :=
  .seq (.ite (.bin .lt (.var 6) (.var 1)) (.seq (.assign 3 (.bin .lt (.var 6) (.var 0))) (.assign 2 (.const 0)))
      (.assign 2 (.const 1)))
    (.seq (.assign 6 (.const 0)) (.assign 7 (.const 0)))

/-- One round. -/
def bernRound : RS 9 := .seq (.det bernSetup) (.seq (bitsRS.rename fBits) (.det bernPost))

/-- **The Bernoulli coin.** -/
def bernRS : RS 9 :=
  .seq (.det bernPre) (.seq (sizeRS.rename fSize) (.seq (.loop (.var 2) bernRound) (.det (.assign 4 (.const 0)))))

/-- The twin's round: declared work `(size D + 1)^e`, `size D` bits, accept below `D`, output `[u < N]`. -/
def bernTwinRound (N D : ℕ) : Rand (Option Bool) :=
  .bind (.work 1 (Nat.size D)) fun _ => .bind (bits (Nat.size D)) fun u =>
    .pure (if u < D then some (decide (u < N)) else none)

/-- **The twin** of the Bernoulli coin. -/
def bernTwin (N D : ℕ) : Rand Bool := Rand.loop (bernTwinRound N D)

/-! ### States -/

/-- Input: `N`, `D`. -/
def bernIn (N D : ℕ) : Fin 9 → ℕ := ![N, D, 0, 0, 0, 0, 0, 0, 0]

/-- Output: `N`, `D`, the result. -/
def bernOut (N D : ℕ) (b : Bool) : Fin 9 → ℕ := ![N, D, 0, b.toNat, 0, 0, 0, 0, 0]

/-- At the loop test, continuing. -/
def bernE (N D : ℕ) : Fin 9 → ℕ := ![N, D, 1, 0, Nat.size D, 0, 0, 0, 0]

/-- At the loop test, exiting with result `b`. -/
def bernX (N D : ℕ) (b : Bool) : Fin 9 → ℕ := ![N, D, 0, b.toNat, Nat.size D, 0, 0, 0, 0]

theorem exec_bernPre (N D : ℕ) : bernPre.exec (bernIn N D) = ![N, D, 1, 0, 0, D, 0, 0, 0] := by
  funext j; fin_cases j <;> simp [bernPre, LS.exec, LE.eval, bernIn, Function.update_apply]

theorem bernPre_comp (N D : ℕ) : (![N, D, 1, 0, 0, D, 0, 0, 0] : Fin 9 → ℕ) ∘ fSize = sv D 0 := by
  funext j; fin_cases j <;> simp [fSize, sv]

theorem merge_fSize (τ : Fin 9 → ℕ) (σ : Fin 2 → ℕ) (j : Fin 9) :
    merge fSize τ σ j = if j = 5 then σ 0 else if j = 4 then σ 1 else τ j := by
  split_ifs with h5 h4
  · subst h5; exact merge_apply fSize_inj τ σ 0
  · subst h4; exact merge_apply fSize_inj τ σ 1
  · exact merge_apply_of _ _ (fun i e => by fin_cases i <;> simp_all [fSize])

theorem merge_size (N D L : ℕ) :
    merge fSize (![N, D, 1, 0, 0, D, 0, 0, 0] : Fin 9 → ℕ) (sv 0 L) = ![N, D, 1, 0, L, 0, 0, 0, 0] := by
  funext j
  rw [merge_fSize]
  fin_cases j <;> simp [sv]

theorem exec_bernSetup (N D : ℕ) :
    bernSetup.exec (bernE N D) = ![N, D, 1, 0, Nat.size D, Nat.size D, 0, 1, 0] := by
  funext j; fin_cases j <;> simp [bernSetup, LS.exec, LE.eval, bernE, Function.update_apply]

theorem bernSetup_comp (N D : ℕ) :
    (![N, D, 1, 0, Nat.size D, Nat.size D, 0, 1, 0] : Fin 9 → ℕ) ∘ fBits = bv (Nat.size D) 0 1 := by
  funext j; fin_cases j <;> simp [fBits, bv]

theorem merge_fBits (τ : Fin 9 → ℕ) (σ : Fin 4 → ℕ) (j : Fin 9) :
    merge fBits τ σ j = if h : 5 ≤ j.val then σ ⟨j.val - 5, by omega⟩ else τ j := by
  split_ifs with h
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 4, fBits i = j := ⟨⟨j.val - 5, by omega⟩, Fin.ext (by simp [fBits]; omega)⟩
    rw [merge_apply fBits_inj]; congr 1
  · exact merge_apply_of _ _ (fun i e => h (by rw [← e]; simp [fBits]))

theorem merge_bits (N D r : ℕ) :
    merge fBits (![N, D, 1, 0, Nat.size D, Nat.size D, 0, 1, 0] : Fin 9 → ℕ) (bv 0 r (2 ^ Nat.size D)) =
      ![N, D, 1, 0, Nat.size D, 0, r, 2 ^ Nat.size D, 0] := by
  funext j
  rw [merge_fBits]
  fin_cases j <;> simp [bv]

theorem exec_bernPost (N D r : ℕ) :
    bernPost.exec ![N, D, 1, 0, Nat.size D, 0, r, 2 ^ Nat.size D, 0] =
      if r < D then bernX N D (decide (r < N)) else bernE N D := by
  funext j
  by_cases h : r < D
  · rw [if_pos h]; fin_cases j <;> simp [bernPost, LS.exec, LE.eval, BOp.f, bernX, h] <;> rfl
  · rw [if_neg h]; fin_cases j <;> simp [bernPost, LS.exec, LE.eval, BOp.f, bernE, h, Function.update_apply]

theorem exec_bernFin (N D : ℕ) (b : Bool) : (LS.assign 4 (.const 0)).exec (bernX N D b) = bernOut N D b := by
  funext j; fin_cases j <;> simp [LS.exec, LE.eval, bernX, bernOut, Function.update_apply]

/-! ### Law -/

theorem law_bernRound (k b₀ N D : ℕ) {e : ℕ} (G : (Fin 9 → ℕ) → ℝ≥0∞) :
    ∑' σ', (bernRound.den k b₀ (bernE N D)).dist σ' * G σ' =
      ∑' r, (bits (Nat.size D)).dist r * G (if r < D then bernX N D (decide (r < N)) else bernE N D) := by
  rw [bernRound, RS.den, tsum_bind, RS.den, tsum_work, tsum_rpure, exec_bernSetup, RS.den, tsum_bind]
  rw [(RS.den_rename fBits_inj k e bitsRS b₀ _).1]
  rw [bernSetup_comp, (bitsRS_law k _ (Nat.size D) (e := e)).1]
  refine tsum_congr fun r => ?_
  congr 1
  rw [merge_bits, RS.den, tsum_work, tsum_rpure, exec_bernPost]

theorem law_bernTwinBody (N D : ℕ) (G : (Fin 9 → ℕ) → ℝ≥0∞) :
    ∑' x, (loopBody (bernTwinRound N D)).dist x * G (Sum.elim (fun _ => bernE N D) (bernX N D) x) =
      ∑' r, (bits (Nat.size D)).dist r * G (if r < D then bernX N D (decide (r < N)) else bernE N D) := by
  rw [loopBody, tsum_bind, bernTwinRound, tsum_work, tsum_bind]
  refine tsum_congr fun r => ?_
  rw [tsum_rpure, tsum_rpure]
  congr 1
  split_ifs <;> rfl

/-- One round with the condition's re-evaluation implements one step of the twin (law). -/
theorem bernStep_law (k b₀ N D : ℕ) {e : ℕ} :
    Impl (Rand.bind (bernRound.den k b₀ (bernE N D)) fun σ' => Rand.bind (Rand.work (condC k b₀ (.var 2) σ') 0)
      fun _ => Rand.pure σ') (loopBody (bernTwinRound N D)) (Sum.elim (fun _ => bernE N D) (bernX N D)) ⊤ e := by
  refine Impl.top_of_law fun G => ?_
  rw [tsum_bind]
  simp_rw [tsum_work, tsum_rpure]
  rw [law_bernRound k b₀ N D (e := e), law_bernTwinBody]

theorem bernE_two (N D : ℕ) : (LE.var 2 : LE 9).eval (bernE N D) ≠ 0 := by simp [LE.eval, bernE]
theorem bernX_two (N D : ℕ) (b : Bool) : (LE.var 2 : LE 9).eval (bernX N D b) = 0 := by simp [LE.eval, bernX]

/-- The loop of the Bernoulli coin implements the twin (law). -/
theorem bernLoop_law (k b₀ N D : ℕ) {e : ℕ} :
    Impl (Rand.iter (bernE N D) (loopBodyD k b₀ (.var 2) (bernRound.den k b₀))) (bernTwin N D) (bernX N D) ⊤ e := by
  have h := RS.impl_loop (e := e) k b₀ (.var 2) bernRound (fun _ => loopBody (bernTwinRound N D))
    (fun _ => bernE N D) (bernX N D) (fun _ => ()) (fun _ => rfl) (fun σ => decide (σ 3 = 1))
    (fun b => by cases b <;> simp [bernX]) (fun _ => bernE_two N D) (bernX_two N D) ⊤ ⊤ ⊤
    (fun _ => bernStep_law k b₀ N D) (fun _ => by simp [ENNReal.top_mul]) (fun _ => le_top)
    (fun _ => by
      rw [loopBody, cost_bind, bernTwinRound, cost_bind, cost_work]
      refine le_trans ?_ le_self_add
      refine le_trans ?_ le_self_add
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)) ()
  refine Impl.top_of_law fun G => ?_
  rw [h.1 G]
  rfl

/-- **The Bernoulli coin implements its twin** (law). -/
theorem bernRS_law (k b₀ N D : ℕ) {e : ℕ} :
    Impl (bernRS.den k b₀ (bernIn N D)) (bernTwin N D) (bernOut N D) ⊤ e := by
  refine Impl.top_of_law fun G => ?_
  rw [bernRS, RS.den, tsum_bind, RS.den, tsum_work, tsum_rpure, exec_bernPre, RS.den, tsum_bind]
  rw [(RS.den_rename fSize_inj k e sizeRS b₀ _).1, bernPre_comp, sizeRS_law, merge_size, zero_add]
  rw [RS.den, tsum_bind, RS.den, tsum_work]
  have : (![N, D, 1, 0, Nat.size D, 0, 0, 0, 0] : Fin 9 → ℕ) = bernE N D := rfl
  rw [this, (bernLoop_law k b₀ N D (e := e)).1]
  refine tsum_congr fun b => ?_
  rw [RS.den, tsum_work, tsum_rpure, exec_bernFin]

/-! ### Cost -/

theorem bitsC_mono {k B B' : ℕ} (h : B ≤ B') : bitsC k B ≤ bitsC k B' := by
  unfold bitsC
  have h1 := opc_mono' (k := k) h
  have h2 := coinC_mono (k := k) h
  omega

theorem opc_le_bitsC (k B : ℕ) : opc k B ≤ bitsC k B := by unfold bitsC; omega

theorem bitsC_scale (k B : ℕ) : bitsC k B ≤ bitsC k 0 * (B + 1) ^ 53 := by
  unfold bitsC
  have h1 := opc_scale k B
  have h2 := coinC_scale k B
  have h3 : (B + 1) ^ 5 ≤ (B + 1) ^ 53 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h4 : 1 ≤ (B + 1) ^ 53 := Nat.one_le_pow _ _ (by omega)
  calc 29 * opc k B + coinC k B + 1 ≤ 29 * (opc k 0 * (B + 1) ^ 53) + coinC k 0 * (B + 1) ^ 53 + (B + 1) ^ 53 := by
        have := Nat.mul_le_mul_left (coinC k 0) h3
        omega
    _ = (29 * opc k 0 + coinC k 0 + 1) * (B + 1) ^ 53 := by ring

/-- The state after drawing the bits. -/
def bernS2 (N D r : ℕ) : Fin 9 → ℕ := ![N, D, 1, 0, Nat.size D, 0, r, 2 ^ Nat.size D, 0]

theorem bernBits_law (k b₀ N D : ℕ) {e : ℕ} :
    Impl ((bitsRS.rename fBits).den k b₀ ![N, D, 1, 0, Nat.size D, Nat.size D, 0, 1, 0]) (bits (Nat.size D))
      (bernS2 N D) ⊤ e := by
  refine Impl.top_of_law fun G => ?_
  rw [(RS.den_rename fBits_inj k e bitsRS b₀ _).1, bernSetup_comp, (bitsRS_law k _ (Nat.size D) (e := e)).1]
  refine tsum_congr fun r => ?_
  rw [merge_bits]; rfl

theorem size_size_le (D : ℕ) : Nat.size (Nat.size D) ≤ Nat.size D := Nat.size_le.2 Nat.lt_two_pow_self

theorem msz_bern_le {N D : ℕ} (hND : N ≤ D) (x : Fin 9 → ℕ) (hx : ∀ j, x j ≤ D ∨ x j ≤ 1 ∨ x j = Nat.size D ∨
    x j < 2 ^ Nat.size D ∨ x j = 2 ^ Nat.size D) : msz x ≤ Nat.size D + 1 := by
  refine msz_le_of _ _ fun j => ?_
  rcases hx j with h | h | h | h | h
  · exact (Nat.size_le_size h).trans (by omega)
  · exact (Nat.size_le_size h).trans (by simp)
  · rw [h]; exact (size_size_le D).trans (by omega)
  · exact (Nat.size_le.2 h).trans (by omega)
  · rw [h, Nat.size_pow]

theorem bernSetup_straight : bernSetup.Straight := by simp [bernSetup, LS.Straight]
theorem bernPost_straight : bernPost.Straight := by simp [bernPost, LS.Straight]

theorem bernSetup_steps (σ : Fin 9 → ℕ) : bernSetup.steps σ = 12 := by simp [bernSetup, LS.steps, LE.steps]

theorem bernPost_steps (σ : Fin 9 → ℕ) : bernPost.steps σ ≤ 23 := by
  simp only [bernPost, LS.steps, LE.steps]
  split_ifs <;> simp [LS.steps, LE.steps]

theorem bernSetup_bm (M : ℕ) : bernSetup.bm M ≤ M + 1 := by
  simp only [bernSetup, LS.bm, LS.bv, LE.bm, Nat.size_zero, Nat.size_one]; omega

theorem bernPost_bm (M : ℕ) : bernPost.bm M ≤ M + 1 := by
  simp only [bernPost, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, Nat.size_zero, Nat.size_one]; omega

/-- **The cost of one round** (with the condition's re-evaluation). -/
theorem bernRound_cost (k b₀ N D : ℕ) (hND : N ≤ D) :
    (Rand.bind (bernRound.den k b₀ (bernE N D)) fun σ' => Rand.bind (Rand.work (condC k b₀ (.var 2) σ') 0)
      fun _ => Rand.pure σ').cost 0 ≤ ((Nat.size D + 40) * bitsC k (max b₀ (2 * Nat.size D + 8)) : ℕ) := by
  set L := Nat.size D with hL
  set B := max b₀ (2 * L + 8) with hB
  have hsuppB : ∀ σ', (bernRound.den k b₀ (bernE N D)).dist σ' ≠ 0 →
      σ' = bernE N D ∨ ∃ b, σ' = bernX N D b := by
    intro σ' hσ'
    have hl := law_bernRound k b₀ N D (e := 0) (fun y => if y = σ' then 1 else 0)
    classical
    rw [tsum_eq_single σ' (fun y hy => by simp [hy]), if_pos rfl, mul_one] at hl
    rw [hl] at hσ'
    obtain ⟨r, hr⟩ : ∃ r, (bits L).dist r * (if (if r < D then bernX N D (decide (r < N)) else bernE N D) = σ' then
        (1 : ℝ≥0∞) else 0) ≠ 0 := not_forall.mp (fun hn => hσ' (ENNReal.tsum_eq_zero.mpr hn))
    split_ifs at hr with h1 h2 h2
    · exact Or.inr ⟨_, h2.symm⟩
    · simp at hr
    · exact Or.inl h2.symm
    · simp at hr
  have hcondB : ∀ σ', (σ' = bernE N D ∨ ∃ b, σ' = bernX N D b) → (condC k b₀ (.var 2 : LE 9) σ' : ℝ≥0∞) ≤ 3 * opc k B := by
    intro σ' h
    have hm : msz σ' ≤ L + 1 := by
      rcases h with rfl | ⟨b, rfl⟩
      · exact msz_bern_le hND _ (fun j => by fin_cases j <;> simp [bernE, hND])
      · exact msz_bern_le hND _ (fun j => by fin_cases j <;> cases b <;> simp [bernX, hND])
    unfold condC
    simp only [LE.steps]
    exact_mod_cast Nat.mul_le_mul_left 3 (opc_mono' (by simp only [bitsE, LE.mb, hB]; omega))
  rw [cost_bind]
  have hsum : ∑' σ', (bernRound.den k b₀ (bernE N D)).dist σ' *
      (Rand.bind (Rand.work (condC k b₀ (.var 2) σ') 0) fun _ => Rand.pure σ').cost 0 ≤ 3 * opc k B := by
    refine tsum_le_of_supp' _ _ _ fun σ' hσ' => ?_
    rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_pure]
    simp only [zero_add, pow_zero, mul_one, add_zero]
    exact hcondB σ' (hsuppB σ' hσ')
  -- the round itself
  have hS1 : bernSetup.exec (bernE N D) = ![N, D, 1, 0, L, L, 0, 1, 0] := exec_bernSetup N D
  have hround : (bernRound.den k b₀ (bernE N D)).cost 0 ≤
      (12 * opc k B : ℕ) + (((L + 2) * bitsC k B : ℕ) + (23 * opc k B : ℕ)) := by
    rw [bernRound]
    refine (RS.cost_seq_le k b₀ _ _ _ (C := ((L + 2) * bitsC k B : ℕ) + (23 * opc k B : ℕ))
      fun σ1 hσ1 => ?_).trans (add_le_add ?_ le_rfl)
    · rw [RS.dist_det _ _ _ _ _ hσ1, hS1]
      refine (RS.cost_seq_le k b₀ _ _ _ (C := ((23 * opc k B : ℕ) : ℝ≥0∞)) fun σ2 hσ2 => ?_).trans
        (add_le_add ?_ le_rfl)
      · obtain ⟨r, hr, rfl⟩ := (bernBits_law k b₀ N D (e := 0)).supp hσ2
        have hrL : r < 2 ^ L := by
          by_contra hc; rw [bits_dist, if_neg hc] at hr; exact hr rfl
        rw [RS.cost_det]
        have hsz : ∀ j, Nat.size (bernS2 N D r j) ≤ L + 1 := fun j =>
          (size_le_msz _ j).trans (msz_bern_le hND _ (fun j => by fin_cases j <;> simp [bernS2, hND, ← hL, hrL]))
        have h1 := bitsS_le_of_straight (b₀ := b₀) bernPost bernPost_straight _ hsz
        have h2 := bernPost_bm (L + 1)
        have h3 := bernPost_steps (bernS2 N D r)
        exact_mod_cast Nat.mul_le_mul h3 (opc_mono' (by omega))
      · have hc := (RS.den_rename fBits_inj k 0 bitsRS b₀ ![N, D, 1, 0, L, L, 0, 1, 0]).2
        rw [zero_add, bernSetup_comp] at hc
        refine hc.trans ((bitsRS_cost k _ L).trans ?_)
        have hout : mszOut fBits (![N, D, 1, 0, L, L, 0, 1, 0] : Fin 9 → ℕ) ≤ L + 1 :=
          (mszOut_le_msz _).trans (msz_bern_le hND _ (fun j => by fin_cases j <;> simp [hND, hL]))
        exact_mod_cast Nat.mul_le_mul_left _ (bitsC_mono (by omega))
    · rw [RS.cost_det, bernSetup_steps]
      have hsz : ∀ j, Nat.size (bernE N D j) ≤ L + 1 := fun j =>
        (size_le_msz _ j).trans (msz_bern_le hND _ (fun j => by fin_cases j <;> simp [bernE, hND]))
      have h1 := bitsS_le_of_straight (b₀ := b₀) bernSetup bernSetup_straight _ hsz
      have h2 := bernSetup_bm (L + 1)
      exact_mod_cast Nat.mul_le_mul_left 12 (opc_mono' (by omega))
  have hob := opc_le_bitsC k B
  calc (bernRound.den k b₀ (bernE N D)).cost 0 + ∑' σ', (bernRound.den k b₀ (bernE N D)).dist σ' *
        (Rand.bind (Rand.work (condC k b₀ (.var 2) σ') 0) fun _ => Rand.pure σ').cost 0
      ≤ ((12 * opc k B : ℕ) + (((L + 2) * bitsC k B : ℕ) + (23 * opc k B : ℕ))) + 3 * opc k B :=
        add_le_add hround hsum
    _ ≤ (((L + 40) * bitsC k B : ℕ) : ℝ≥0∞) := by
        have : 12 * opc k B + ((L + 2) * bitsC k B + 23 * opc k B) + 3 * opc k B ≤ (L + 40) * bitsC k B := by
          nlinarith
        exact_mod_cast this

/-- The constant of the Bernoulli coin. -/
def KR (k b₀ : ℕ) : ℕ := 40 * 9 ^ 53 * bitsC k 0 * (b₀ + 1) ^ 53

theorem absorb_bitsC (k b₀ L : ℕ) : (L + 40) * bitsC k (max b₀ (2 * L + 8)) ≤ KR k b₀ * (L + 1) ^ 54 := by
  have h1 := bitsC_scale k (max b₀ (2 * L + 8))
  have h2 : max b₀ (2 * L + 8) + 1 ≤ 9 * ((b₀ + 1) * (L + 1)) := by
    rcases le_total b₀ (2 * L + 8) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have h3 : (max b₀ (2 * L + 8) + 1) ^ 53 ≤ 9 ^ 53 * ((b₀ + 1) ^ 53 * (L + 1) ^ 53) := by
    calc (max b₀ (2 * L + 8) + 1) ^ 53 ≤ (9 * ((b₀ + 1) * (L + 1))) ^ 53 := Nat.pow_le_pow_left h2 _
      _ = 9 ^ 53 * ((b₀ + 1) ^ 53 * (L + 1) ^ 53) := by rw [mul_pow, mul_pow]
  have h4 : L + 40 ≤ 40 * (L + 1) := by omega
  unfold KR
  generalize (9 : ℕ) ^ 53 = c at h3 ⊢
  calc (L + 40) * bitsC k (max b₀ (2 * L + 8)) ≤ 40 * (L + 1) * (bitsC k 0 * (c * ((b₀ + 1) ^ 53 * (L + 1) ^ 53))) :=
        Nat.mul_le_mul h4 (h1.trans (Nat.mul_le_mul_left _ h3))
    _ = 40 * c * bitsC k 0 * (b₀ + 1) ^ 53 * (L + 1) ^ 54 := by ring

theorem bernTwinRound_cost (N D e : ℕ) :
    (bernTwinRound N D).cost e = (((Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) + Nat.size D := by
  rw [bernTwinRound, cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_bind, bits_cost]
  simp [cost_pure]

theorem loopBody_cost (p : Rand (Option Bool)) (e : ℕ) : (loopBody p).cost e = p.cost e := by
  rw [loopBody, cost_bind]; simp [cost_pure]

theorem bernTwin_cost_ge (N D e : ℕ) : (((Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) ≤ (bernTwin N D).cost e := by
  rw [bernTwin, cost_loop, bernTwinRound_cost]
  calc (((Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) ≤ (((Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) + Nat.size D := le_self_add
    _ = ((((Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) + Nat.size D) * 1 := (mul_one _).symm
    _ ≤ _ := by
        gcongr
        exact ENNReal.one_le_inv.2 tsub_le_self

/-- A polynomial in `L` of degree 54 is paid by `(L + 1)^e`. -/
theorem pow54_le (L e : ℕ) (he : 54 ≤ e) : (L + 1) ^ 54 ≤ (L + 1) ^ e := Nat.pow_le_pow_right (by omega) he

/-- One round implements one step of the twin, with constant `KR`. -/
theorem bernStep_impl (k b₀ N D : ℕ) (hND : N ≤ D) {e : ℕ} (he : 54 ≤ e) :
    Impl (Rand.bind (bernRound.den k b₀ (bernE N D)) fun σ' => Rand.bind (Rand.work (condC k b₀ (.var 2) σ') 0)
      fun _ => Rand.pure σ') (loopBody (bernTwinRound N D)) (Sum.elim (fun _ => bernE N D) (bernX N D))
      (KR k b₀) e := by
  refine Impl.of_top (bernStep_law k b₀ N D) ?_
  refine (bernRound_cost k b₀ N D hND).trans ?_
  rw [loopBody_cost, bernTwinRound_cost]
  have h := (absorb_bitsC k b₀ (Nat.size D)).trans (Nat.mul_le_mul_left _ (pow54_le (Nat.size D) e he))
  calc ((((Nat.size D + 40) * bitsC k (max b₀ (2 * Nat.size D + 8))) : ℕ) : ℝ≥0∞)
      ≤ ((KR k b₀ * (Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) := by exact_mod_cast h
    _ ≤ KR k b₀ * ((((Nat.size D + 1) ^ e : ℕ) : ℝ≥0∞) + Nat.size D + 1) := by
        push_cast; gcongr; rw [add_assoc]; exact le_self_add

theorem bernPre_straight : bernPre.Straight := by simp [bernPre, LS.Straight]
theorem bernPre_steps (σ : Fin 9 → ℕ) : bernPre.steps σ = 9 := by simp [bernPre, LS.steps, LE.steps]
theorem bernPre_bm (M : ℕ) : bernPre.bm M ≤ M + 1 := by
  simp only [bernPre, LS.bm, LS.bv, LE.bm, Nat.size_zero, Nat.size_one]; omega

theorem bernSize_pt (k b₀ N D : ℕ) :
    IsPt ((sizeRS.rename fSize).den k b₀ ![N, D, 1, 0, 0, D, 0, 0, 0]) (bernE N D) := by
  intro G
  rw [(RS.den_rename fSize_inj k 0 sizeRS b₀ _).1, bernPre_comp, sizeRS_law, merge_size, zero_add]
  rfl

/-- **The Bernoulli coin implements its twin.** -/
theorem bernRS_impl (k b₀ N D : ℕ) (hND : N ≤ D) {e : ℕ} (he : 54 ≤ e) :
    Impl (bernRS.den k b₀ (bernIn N D)) (bernTwin N D) (bernOut N D) (24 * KR k b₀) e := by
  refine Impl.of_top (bernRS_law k b₀ N D) ?_
  set L := Nat.size D with hL
  set B := max b₀ (2 * L + 8) with hB
  set T := (bernTwin N D).cost e with hT
  have hTge : (((L + 1) ^ e : ℕ) : ℝ≥0∞) ≤ T := bernTwin_cost_ge N D e
  have hKL : (((L + 40) * bitsC k B : ℕ) : ℝ≥0∞) ≤ KR k b₀ * T := by
    have h := (absorb_bitsC k b₀ L).trans (Nat.mul_le_mul_left _ (pow54_le L e he))
    calc (((L + 40) * bitsC k B : ℕ) : ℝ≥0∞) ≤ ((KR k b₀ * (L + 1) ^ e : ℕ) : ℝ≥0∞) := by exact_mod_cast h
      _ ≤ KR k b₀ * T := by push_cast; gcongr; exact_mod_cast hTge
  have hob := opc_le_bitsC k B
  have hmszE : ∀ b, msz (bernX N D b) ≤ L + 1 := fun b =>
    msz_bern_le hND _ (fun j => by fin_cases j <;> cases b <;> simp [bernX, hND])
  have hmszE' : msz (bernE N D) ≤ L + 1 := msz_bern_le hND _ (fun j => by fin_cases j <;> simp [bernE, hND])
  -- the loop
  have hloop := RS.loop_cost_le (e := e) k b₀ (.var 2) bernRound (fun _ => loopBody (bernTwinRound N D))
    (fun _ => bernE N D) (bernX N D) (fun _ => ()) (fun _ => rfl) (fun σ => decide (σ 3 = 1))
    (fun b => by cases b <;> simp [bernX]) (fun _ => bernE_two N D) (bernX_two N D) (KR k b₀) (2 * KR k b₀)
    (2 * opc k B) (fun _ => bernStep_impl k b₀ N D hND he)
    (fun _ => by
      rw [loopBody_cost, bernTwinRound_cost]
      have h1 : opc k (bitsE b₀ (.var 2 : LE 9) (bernE N D)) ≤ opc k B :=
        opc_mono' (by simp only [bitsE, LE.mb, hB]; omega)
      have h2 := (absorb_bitsC k b₀ L).trans (Nat.mul_le_mul_left _ (pow54_le L e he))
      have h3 : 2 * opc k (bitsE b₀ (.var 2 : LE 9) (bernE N D)) ≤ 2 * (KR k b₀ * (L + 1) ^ e) := by
        have := Nat.mul_le_mul_left (bitsC k B) (show 1 ≤ L + 40 by omega)
        nlinarith
      calc (2 : ℝ≥0∞) * (opc k (bitsE b₀ (.var 2 : LE 9) (bernE N D)) : ℝ≥0∞) ≤
            ((2 * (KR k b₀ * (L + 1) ^ e) : ℕ) : ℝ≥0∞) := by
            exact_mod_cast h3
        _ ≤ 2 * KR k b₀ * ((((L + 1) ^ e : ℕ) : ℝ≥0∞) + L + 1) := by
            push_cast; rw [mul_assoc]; gcongr; rw [add_assoc]; exact le_self_add)
    (fun b => by
      have : opc k (bitsE b₀ (.var 2 : LE 9) (bernX N D b)) ≤ opc k B :=
        opc_mono' (by have := hmszE b; simp only [bitsE, LE.mb, hB]; omega)
      exact_mod_cast Nat.mul_le_mul_left 2 this)
    (fun _ => by
      rw [loopBody_cost, bernTwinRound_cost]
      refine le_trans ?_ le_self_add
      exact_mod_cast Nat.one_le_pow _ _ (by omega)) ()
  have hloopT : (Rand.iter () fun _ => loopBody (bernTwinRound N D)).cost e = T := rfl
  rw [hloopT] at hloop
  -- the program
  rw [bernRS]
  refine (RS.cost_seq_le k b₀ _ _ _ (C := ((17 * (L + 2) * opc k B : ℕ) : ℝ≥0∞) + (((3 * opc k B : ℕ) : ℝ≥0∞) +
      (2 * (KR k b₀ + 2 * KR k b₀) * (T + 1) + (2 * opc k B : ℕ)) + (3 * opc k B : ℕ))) fun σ1 hσ1 => ?_).trans ?_
  · rw [RS.dist_det _ _ _ _ _ hσ1, exec_bernPre]
    refine (RS.cost_seq_le k b₀ _ _ _ (C := (((3 * opc k B : ℕ) : ℝ≥0∞) +
        (2 * (KR k b₀ + 2 * KR k b₀) * (T + 1) + (2 * opc k B : ℕ)) + (3 * opc k B : ℕ))) fun σ2 hσ2 => ?_).trans
      (add_le_add ?_ le_rfl)
    · have hσ2' : σ2 = bernE N D := (bernSize_pt k b₀ N D).dist_ne hσ2
      subst hσ2'
      refine (RS.cost_seq_le k b₀ _ _ _ (C := ((3 * opc k B : ℕ) : ℝ≥0∞)) fun σ3 hσ3 => ?_).trans
        (add_le_add ?_ le_rfl)
      · obtain ⟨b, -, rfl⟩ := (bernLoop_law k b₀ N D (e := 0)).supp (by
          rw [RS.den] at hσ3; rwa [dist_bind_work] at hσ3)
        rw [RS.cost_det]
        have hsz : ∀ j, Nat.size (bernX N D b j) ≤ L + 1 := fun j => (size_le_msz _ j).trans (hmszE b)
        have h1 := bitsS_le_of_straight (b₀ := b₀) (LS.assign 4 (.const 0) : LS 9) (by simp [LS.Straight]) _ hsz
        have h2 : (LS.assign 4 (.const 0) : LS 9).bm (L + 1) = 0 := by simp [LS.bm, LE.bm]
        have h3 : (LS.assign 4 (.const 0) : LS 9).steps (bernX N D b) = 3 := by simp [LS.steps, LE.steps]
        rw [h3]
        exact_mod_cast Nat.mul_le_mul_left 3 (opc_mono' (by omega))
      · rw [RS.den, Rand.cost_bind_work]
        simp only [pow_zero, mul_one]
        refine add_le_add ?_ (by push_cast; exact hloop)
        unfold condC
        simp only [LE.steps]
        exact_mod_cast Nat.mul_le_mul_left 3 (opc_mono' (by simp only [bitsE, LE.mb, hB]; omega))
    · have hc := (RS.den_rename fSize_inj k 0 sizeRS b₀ ![N, D, 1, 0, 0, D, 0, 0, 0]).2
      rw [zero_add, bernPre_comp] at hc
      refine hc.trans ((sizeRS_cost k _ D 0).trans ?_)
      have hout : mszOut fSize (![N, D, 1, 0, 0, D, 0, 0, 0] : Fin 9 → ℕ) ≤ L + 1 :=
        (mszOut_le_msz _).trans (msz_bern_le hND _ (fun j => by fin_cases j <;> simp [hND]))
      have : (Nat.size D + 2) * (17 * opc k (max (max b₀ (mszOut fSize (![N, D, 1, 0, 0, D, 0, 0, 0] : Fin 9 → ℕ)))
          (Nat.size D + Nat.size 0 + 6))) ≤ 17 * (L + 2) * opc k B := by
        have := opc_mono' (k := k) (show max (max b₀ (mszOut fSize (![N, D, 1, 0, 0, D, 0, 0, 0] : Fin 9 → ℕ)))
          (Nat.size D + Nat.size 0 + 6) ≤ B by simp only [Nat.size_zero, hB]; omega)
        calc (Nat.size D + 2) * (17 * opc k (max (max b₀ (mszOut fSize (![N, D, 1, 0, 0, D, 0, 0, 0] : Fin 9 → ℕ)))
              (Nat.size D + Nat.size 0 + 6))) ≤ (L + 2) * (17 * opc k B) :=
              Nat.mul_le_mul le_rfl (Nat.mul_le_mul_left 17 this)
          _ = 17 * (L + 2) * opc k B := by ring
      exact_mod_cast this
  · rw [RS.cost_det, bernPre_steps]
    have hsz : ∀ j, Nat.size (bernIn N D j) ≤ L + 1 := fun j =>
      (size_le_msz _ j).trans (msz_bern_le hND _ (fun j => by fin_cases j <;> simp [bernIn, hND]))
    have h1 := bitsS_le_of_straight (b₀ := b₀) bernPre bernPre_straight _ hsz
    have h2 := bernPre_bm (L + 1)
    have h3 : opc k (bitsS b₀ bernPre (bernIn N D)) ≤ opc k B := opc_mono' (by omega)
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
    calc ((9 * opc k (bitsS b₀ bernPre (bernIn N D)) : ℕ) : ℝ≥0∞) + (((17 * (L + 2) * opc k B : ℕ) : ℝ≥0∞) +
          (((3 * opc k B : ℕ) : ℝ≥0∞) + (2 * (KR k b₀ + 2 * KR k b₀) * (T + 1) + (2 * opc k B : ℕ)) +
            (3 * opc k B : ℕ)))
        ≤ (((9 * opc k B + (17 * (L + 2) * opc k B + (3 * opc k B + 2 * opc k B + 3 * opc k B)) : ℕ) : ℝ≥0∞) +
          2 * (KR k b₀ + 2 * KR k b₀) * (T + 1)) := by
          have : ((9 * opc k (bitsS b₀ bernPre (bernIn N D)) : ℕ) : ℝ≥0∞) ≤ ((9 * opc k B : ℕ) : ℝ≥0∞) := by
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

/-! ### The twin and `Rand.bernoulli` -/

theorem two_pow_size_le {D : ℕ} (hD : 0 < D) : 2 ^ Nat.size D ≤ 2 * D := by
  have h := Nat.lt_size.1 (show Nat.size D - 1 < Nat.size D by have := Nat.size_pos.2 hD; omega)
  calc 2 ^ Nat.size D = 2 * 2 ^ (Nat.size D - 1) := by
        rw [← pow_succ']; congr 1; have := Nat.size_pos.2 hD; omega
    _ ≤ 2 * D := by gcongr

theorem bernTwin_none_card (D : ℕ) (N : ℕ) :
    ((Finset.range (2 ^ Nat.size D)).filter fun u =>
      (if u < D then some (decide (u < N)) else none) = none).card = 2 ^ Nat.size D - D := by
  rw [← card_range_filter_not_lt]; congr 1; ext u; simp

/-- The law of the twin. -/
theorem bernTwin_dist (N D : ℕ) (hD : 0 < D) (hND : N ≤ D) (b : Bool) :
    (bernTwin N D).dist b = ENNReal.ofReal (if b then (N : ℝ) / D else 1 - (N : ℝ) / D) := by
  have hcN : D ≤ 2 ^ Nat.size D := (Nat.lt_size_self D).le
  rw [bernTwin, bernTwinRound, dist_loop_bits _ _ _ D hD hcN (bernTwin_none_card D N)]
  cases b with
  | true =>
    rw [show ((Finset.range (2 ^ Nat.size D)).filter fun u =>
        (if u < D then some (decide (u < N)) else none) = some true) =
        (Finset.range (2 ^ Nat.size D)).filter fun u => u < N by
      ext u; simp only [Finset.mem_filter, Finset.mem_range]; split_ifs with h
      · simp
      · simp; omega,
      card_range_filter_lt _ _ (hND.trans hcN)]
    simp only [ite_true]
    rw [ofReal_natdiv _ _ hD]
  | false =>
    rw [show ((Finset.range (2 ^ Nat.size D)).filter fun u =>
        (if u < D then some (decide (u < N)) else none) = some false) =
        ((Finset.range D).filter fun u => ¬ u < N) by
      ext u; simp only [Finset.mem_filter, Finset.mem_range]; split_ifs with h <;> simp <;> omega,
      card_range_filter_not_lt]
    simp only [Bool.false_eq_true, ite_false]
    rw [show (1 : ℝ) - (N : ℝ) / D = ((D - N : ℕ) : ℝ) / (D : ℝ) by
      rw [Nat.cast_sub hND, sub_div, div_self (by exact_mod_cast hD.ne')], ofReal_natdiv _ _ hD]

/-- The cost of the twin. -/
theorem bernTwin_cost (N D e : ℕ) (hD : 0 < D) :
    (bernTwin N D).cost e ≤ ((2 * ((Nat.size D + 1) ^ e + Nat.size D) : ℕ) : ℝ≥0∞) :=
  cost_loop_bits_le e _ _ _ D hD (Nat.lt_size_self D).le (two_pow_size_le hD) (bernTwin_none_card D N)

/-- `Rand.bernoulli q` costs at least its declared work. -/
theorem bernoulli_cost_ge (q : ℚ) (e : ℕ) : (((bitSize q + 1) ^ e : ℕ) : ℝ≥0∞) ≤ (Rand.bernoulli q).cost e := by
  rw [Rand.bernoulli, cost_loop, Rand.cost_bind_work]
  refine le_trans ?_ (le_mul_of_one_le_right' (ENNReal.one_le_inv.2 tsub_le_self))
  rw [one_mul]
  exact le_self_add

/-- A law-preserving change of the implemented program with a cost ratio. -/
theorem Impl.trans_law {α β : Type} {p : Rand α} {q r : Rand β} {F : β → α} {K K' : ℝ≥0∞} {e : ℕ}
    (h : Impl p q F K e) (hl : ∀ b, q.dist b = r.dist b) (hc : q.cost e ≤ K' * (r.cost e + 1)) :
    Impl p r F (K * (K' + 1)) e := by
  refine ⟨fun G => by rw [h.1 G]; exact tsum_congr fun b => by rw [hl b], ?_⟩
  calc p.cost 0 ≤ K * (q.cost e + 1) := h.2
    _ ≤ K * (K' * (r.cost e + 1) + 1) := by gcongr
    _ ≤ K * (K' * (r.cost e + 1) + (r.cost e + 1)) := by gcongr; exact le_add_self
    _ = K * (K' + 1) * (r.cost e + 1) := by ring

/-- **The Bernoulli coin implements `Rand.bernoulli q`** when `N / D = q` and `D` has at most `c₁ (bitSize q + 1)`
bits (plus one). -/
theorem bernRS_bernoulli (k b₀ N D : ℕ) (q : ℚ) (hD : 0 < D) (hND : N ≤ D) (hq : ((N : ℚ) / D) = q) (c₁ : ℕ)
    (hc₁ : Nat.size D + 1 ≤ c₁ * (bitSize q + 1)) {e : ℕ} (he : 54 ≤ e) :
    Impl (bernRS.den k b₀ (bernIn N D)) (Rand.bernoulli q) (bernOut N D) (24 * KR k b₀ * (4 * c₁ ^ e + 1)) e := by
  have h0 : 0 ≤ q := by rw [← hq]; positivity
  have h1 : q ≤ 1 := by
    rw [← hq, div_le_one (by exact_mod_cast hD)]; exact_mod_cast hND
  refine Impl.trans_law (bernRS_impl k b₀ N D hND he) (fun b => ?_) ?_
  · rw [bernTwin_dist N D hD hND, bernoulli_dist q h0 h1, ← hq]
    push_cast; rfl
  · refine (bernTwin_cost N D e hD).trans ?_
    have hg := bernoulli_cost_ge q e
    have hpow : (Nat.size D + 1) ^ e ≤ c₁ ^ e * (bitSize q + 1) ^ e := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hc₁ e
    have hL : Nat.size D ≤ (Nat.size D + 1) ^ e := le_trans (by omega) (Nat.le_self_pow (by omega) _)
    calc ((2 * ((Nat.size D + 1) ^ e + Nat.size D) : ℕ) : ℝ≥0∞) ≤ ((4 * (c₁ ^ e * (bitSize q + 1) ^ e) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast (by omega : 2 * ((Nat.size D + 1) ^ e + Nat.size D) ≤ 4 * (c₁ ^ e * (bitSize q + 1) ^ e))
      _ ≤ 4 * c₁ ^ e * ((Rand.bernoulli q).cost e + 1) := by
          push_cast; rw [mul_assoc]; gcongr
          exact (by exact_mod_cast hg : (((bitSize q + 1) ^ e : ℕ) : ℝ≥0∞) ≤ _).trans' (by push_cast; rfl)
            |>.trans le_self_add

end Comp

end

end RM

end RegularSampling
