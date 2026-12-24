/-
  M5, random LOOP components: `Bernoulli(q^i)` by `i` Bernoulli(q) coins (`Rand.bernoulliPow`).

  Layout (`Fin 11`): variables 0–8 are the Bernoulli coin's (`RSBern`), 9 is the counter `r`, 10 the result. The loop
  runs while `r ≠ 0`; each round flips the coin and, on heads, decrements `r` (on tails it clears `r`), keeping the
  last coin in the result. Its twin `twinPow q s` merges the final check into the last round (state `s = r − 1`); it
  has the law and cost of `bernoulliPow q (s + 1)` (`twinPow_law`, `twinPow_cost`). `powRS_bernoulliPow`: for `i ≥ 1`
  the program implements `bernoulliPow q i` with constant `10 · KPow`, polynomial in the ambient bound, for `e ≥ 107`.
-/
import RegularSampling.Machine.RM.RSUnif

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

namespace Comp

/-! ### The program -/

def fPow : Fin 9 → Fin 11 := fun i => ⟨i.val, by omega⟩

theorem fPow_inj : Function.Injective fPow := fun i j h => Fin.ext (by simpa [fPow] using congrArg Fin.val h)

/-- result := coin; if coin then r := r − 1 else r := 0; clear the coin. -/
def powPost : LS 11 :=
  .seq (.assign 10 (.var 3))
    (.seq (.ite (.var 3) (.assign 9 (.bin .sub (.var 9) (.const 1))) (.assign 9 (.const 0))) (.assign 3 (.const 0)))

def powRound : RS 11 := .seq (bernRS.rename fPow) (.det powPost)

/-- **Bernoulli(q^r)**: result := 1, then rounds while `r ≠ 0`. -/
def powRS : RS 11 := .seq (.det (.assign 10 (.const 1))) (.loop (.var 9) powRound)

def powIn (N D r : ℕ) : Fin 11 → ℕ := ![N, D, 0, 0, 0, 0, 0, 0, 0, r, 0]

def powE (N D r : ℕ) : Fin 11 → ℕ := ![N, D, 0, 0, 0, 0, 0, 0, 0, r, 1]

def powOut (N D : ℕ) (b : Bool) : Fin 11 → ℕ := ![N, D, 0, 0, 0, 0, 0, 0, 0, 0, b.toNat]

/-- The state after the coin. -/
def powB (N D r : ℕ) (b : Bool) : Fin 11 → ℕ := ![N, D, 0, b.toNat, 0, 0, 0, 0, 0, r, 1]

/-- The state after a round from counter `s + 1`. -/
def powNext (N D s : ℕ) (b : Bool) : Fin 11 → ℕ :=
  if b then (if s = 0 then powOut N D true else powE N D s) else powOut N D false

/-- The twin's round at counter `s + 1`. -/
def twinPowBody (q : ℚ) (s : ℕ) : Rand (ℕ ⊕ Bool) :=
  .bind (.work 1 (Nat.log2 (s + 1))) fun _ => .bind (bernoulli q) fun b =>
    .pure (if b then (if s = 0 then .inr true else .inl (s - 1)) else .inr false)

/-- **The twin**: `Bernoulli(q^(s+1))`. -/
def twinPow (q : ℚ) (s : ℕ) : Rand Bool := .iter s (twinPowBody q)

theorem exec_powInit (N D r : ℕ) : (LS.assign 10 (.const 1) : LS 11).exec (powIn N D r) = powE N D r := by
  funext j; fin_cases j <;> simp [LS.exec, LE.eval, powIn, powE, Function.update_apply]

theorem powE_comp (N D r : ℕ) : powE N D r ∘ fPow = bernIn N D := by
  funext j; fin_cases j <;> rfl

theorem merge_fPow (τ : Fin 11 → ℕ) (σ : Fin 9 → ℕ) (j : Fin 11) :
    merge fPow τ σ j = if h : j.val < 9 then σ ⟨j.val, h⟩ else τ j := by
  split_ifs with h
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 9, fPow i = j := ⟨⟨j.val, h⟩, Fin.ext rfl⟩
    rw [merge_apply fPow_inj]; rfl
  · exact merge_apply_of _ _ (fun i e => h (by rw [← e]; simp [fPow]))

theorem merge_pow (N D r : ℕ) (b : Bool) : merge fPow (powE N D r) (bernOut N D b) = powB N D r b := by
  funext j; rw [merge_fPow]; fin_cases j <;> simp [bernOut, powE, powB]

theorem exec_powPost (N D s : ℕ) (b : Bool) : powPost.exec (powB N D (s + 1) b) = powNext N D s b := by
  funext j
  cases b with
  | false => fin_cases j <;> simp [powPost, LS.exec, LE.eval, BOp.f, powB, powNext, powOut, Function.update_apply]
  | true =>
    by_cases hs : s = 0
    · subst hs
      fin_cases j <;> simp [powPost, LS.exec, LE.eval, BOp.f, powB, powNext, powOut, Function.update_apply]
    · fin_cases j <;> simp [powPost, LS.exec, LE.eval, BOp.f, powB, powNext, powE, hs, Function.update_apply]

/-! ### Law -/

section Law

variable (k b₀ N D : ℕ) (q : ℚ) (hD : 0 < D) (hND : N ≤ D) (hq : ((N : ℚ) / D) = q) (c₁ : ℕ)
  (hc₁ : Nat.size D + 1 ≤ c₁ * (bitSize q + 1))
include hD hND hq hc₁

theorem law_powRound (s : ℕ) (G : (Fin 11 → ℕ) → ℝ≥0∞) :
    ∑' σ', (powRound.den k b₀ (powE N D (s + 1))).dist σ' * G σ' =
      ∑' b, (bernoulli q).dist b * G (powNext N D s b) := by
  rw [powRound, RS.den, tsum_bind, (RS.den_rename fPow_inj k 54 bernRS b₀ _).1, powE_comp,
    (bernRS_bernoulli k _ N D q hD hND hq c₁ hc₁ (e := 54) le_rfl).1]
  refine tsum_congr fun b => ?_
  congr 1
  rw [merge_pow, RS.den, tsum_work, tsum_rpure, exec_powPost]

theorem powStep_law (s : ℕ) {e : ℕ} :
    Impl (Rand.bind (powRound.den k b₀ (powE N D (s + 1))) fun σ' =>
        Rand.bind (Rand.work (condC k b₀ (.var 9) σ') 0) fun _ => Rand.pure σ')
      (twinPowBody q s) (Sum.elim (fun s => powE N D (s + 1)) (powOut N D)) ⊤ e := by
  refine Impl.top_of_law fun G => ?_
  rw [tsum_bind]
  simp_rw [tsum_work, tsum_rpure]
  rw [law_powRound k b₀ N D q hD hND hq c₁ hc₁, twinPowBody, tsum_work, tsum_bind]
  refine tsum_congr fun b => ?_
  rw [tsum_rpure]
  congr 1
  cases b with
  | false => rfl
  | true =>
    by_cases hs : s = 0
    · simp [powNext, hs]
    · simp only [powNext, hs, if_false, if_true, Sum.elim_inl]
      congr 2; omega

theorem powLoop_law (s : ℕ) {e : ℕ} :
    Impl (Rand.iter (powE N D (s + 1)) (loopBodyD k b₀ (.var 9) (powRound.den k b₀))) (twinPow q s)
      (powOut N D) ⊤ e := by
  have h := RS.impl_loop (e := e) k b₀ (.var 9) powRound (twinPowBody q)
    (fun s => powE N D (s + 1)) (powOut N D) (fun σ => σ 9 - 1) (fun s => by simp [powE])
    (fun σ => decide (σ 10 = 1)) (fun b => by cases b <;> simp [powOut])
    (fun s => by simp [LE.eval, powE]) (fun b => by simp [LE.eval, powOut]) ⊤ ⊤ ⊤
    (fun s => powStep_law k b₀ N D q hD hND hq c₁ hc₁ s) (fun _ => by simp [ENNReal.top_mul]) (fun _ => le_top)
    (fun s => by
      rw [twinPowBody, cost_bind, cost_work]
      refine le_trans ?_ le_self_add
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)) s
  refine Impl.top_of_law fun G => ?_
  rw [h.1 G]
  rfl

end Law


/-! ### The twin and `bernoulliPow` -/

theorem law_bernoulliPow_zero (q : ℚ) (G : Bool → ℝ≥0∞) :
    ∑' b, (bernoulliPow q 0).dist b * G b = G true := by
  rw [bernoulliPow, tsum_iter_unfold, powBody, if_pos rfl, tsum_rpure]; rfl

theorem law_bernoulliPow_succ (q : ℚ) (s : ℕ) (G : Bool → ℝ≥0∞) :
    ∑' b, (bernoulliPow q (s + 1)).dist b * G b =
      ∑' b, (bernoulli q).dist b * (if b then ∑' b', (bernoulliPow q s).dist b' * G b' else G false) := by
  rw [bernoulliPow, tsum_iter_unfold, powBody, if_neg (by omega), tsum_work, tsum_bind]
  refine tsum_congr fun b => ?_
  rw [tsum_rpure]
  cases b <;> rfl

theorem law_twinPow (q : ℚ) (s : ℕ) (G : Bool → ℝ≥0∞) :
    ∑' b, (twinPow q s).dist b * G b =
      ∑' b, (bernoulli q).dist b * (if b then (if s = 0 then G true else ∑' b', (twinPow q (s - 1)).dist b' * G b')
        else G false) := by
  rw [twinPow, tsum_iter_unfold, twinPowBody, tsum_work, tsum_bind]
  refine tsum_congr fun b => ?_
  rw [tsum_rpure]
  cases b with
  | false => rfl
  | true => by_cases hs : s = 0 <;> simp [hs] <;> rfl

/-- The twin has the law of `bernoulliPow q (s + 1)`. -/
theorem twinPow_law (q : ℚ) (s : ℕ) : ∀ G : Bool → ℝ≥0∞,
    ∑' b, (twinPow q s).dist b * G b = ∑' b, (bernoulliPow q (s + 1)).dist b * G b := by
  induction s with
  | zero =>
    intro G
    rw [law_twinPow, law_bernoulliPow_succ, law_bernoulliPow_zero]
    refine tsum_congr fun b => ?_
    cases b <;> simp
  | succ s ih =>
    intro G
    rw [law_twinPow, law_bernoulliPow_succ]
    refine tsum_congr fun b => ?_
    cases b with
    | false => simp
    | true =>
      have h1 : s + 1 - 1 = s := by omega
      simp only [ite_true, Nat.add_one_ne_zero, ite_false, h1]
      rw [ih G]

theorem cost_bernoulliPow_zero (q : ℚ) (e : ℕ) : (bernoulliPow q 0).cost e = 0 := by
  rw [bernoulliPow, cost_iter]
  have := iterCostLim_fix (fun r x => (powBody q r).dist x) (fun r => (powBody q r).cost e) 0
  unfold iterCostLim at this
  rw [this]
  unfold costOp
  dsimp only
  simp only [powBody, ↓reduceIte, cost_pure, zero_add]
  rw [tsum_rpure]; rfl

theorem cost_bernoulliPow_succ (q : ℚ) (s e : ℕ) : (bernoulliPow q (s + 1)).cost e =
    (twinPowBody q s).cost e + (bernoulli q).dist true * (bernoulliPow q s).cost e := by
  rw [bernoulliPow, cost_iter]
  have := iterCostLim_fix (fun r x => (powBody q r).dist x) (fun r => (powBody q r).cost e) (s + 1)
  unfold iterCostLim at this
  rw [this]
  unfold costOp
  dsimp only
  have hc : (powBody q (s + 1)).cost e = (twinPowBody q s).cost e := by
    rw [powBody, if_neg (by omega), twinPowBody]
    simp only [cost_bind, cost_pure, mul_zero, tsum_zero, add_zero]
  rw [hc, powBody, if_neg (by omega), tsum_work, tsum_bind]
  congr 1
  rw [tsum_bool, tsum_rpure, tsum_rpure]
  simp only [Bool.false_eq_true, if_false, Sum.elim_inr, mul_zero, zero_add, if_true, Sum.elim_inl,
    Nat.add_sub_cancel]
  rw [bernoulliPow, cost_iter]

theorem cost_twinPow (q : ℚ) (s e : ℕ) : (twinPow q s).cost e =
    (twinPowBody q s).cost e + (if s = 0 then 0 else (bernoulli q).dist true * (twinPow q (s - 1)).cost e) := by
  rw [twinPow, cost_iter]
  have := iterCostLim_fix (fun r x => (twinPowBody q r).dist x) (fun r => (twinPowBody q r).cost e) s
  unfold iterCostLim at this
  rw [this]
  unfold costOp
  dsimp only
  congr 1
  rw [twinPowBody, tsum_work, tsum_bind, tsum_bool, tsum_rpure, tsum_rpure]
  by_cases hs : s = 0
  · simp [hs]
  · simp only [Bool.false_eq_true, if_false, Sum.elim_inr, mul_zero, zero_add, if_true, hs, Sum.elim_inl]
    rw [twinPow, cost_iter]

/-- The twin has the cost of `bernoulliPow q (s + 1)`. -/
theorem twinPow_cost (q : ℚ) (e : ℕ) : ∀ s, (twinPow q s).cost e = (bernoulliPow q (s + 1)).cost e
  | 0 => by rw [cost_twinPow, cost_bernoulliPow_succ, cost_bernoulliPow_zero]; simp
  | s + 1 => by
    rw [cost_twinPow, cost_bernoulliPow_succ, if_neg (by omega), Nat.add_sub_cancel, twinPow_cost q e s]

/-! ### Cost toolkit -/

theorem pow_add_le_two (x y n : ℕ) : (x + y) ^ n ≤ 2 ^ n * (x ^ n + y ^ n) := by
  rcases le_total x y with h | h
  · calc (x + y) ^ n ≤ (2 * y) ^ n := Nat.pow_le_pow_left (by omega) n
      _ = 2 ^ n * y ^ n := mul_pow 2 y n
      _ ≤ 2 ^ n * (x ^ n + y ^ n) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  · calc (x + y) ^ n ≤ (2 * x) ^ n := Nat.pow_le_pow_left (by omega) n
      _ = 2 ^ n * x ^ n := mul_pow 2 x n
      _ ≤ 2 ^ n * (x ^ n + y ^ n) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

theorem max_add_one_le (b X : ℕ) : max b X + 1 ≤ (b + 1) * (X + 1) := by
  rcases le_total b X with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

theorem opc_max_le (k b₀ X : ℕ) : opc k (max b₀ X) ≤ opc k 0 * (b₀ + 1) ^ 53 * (X + 1) ^ 53 := by
  refine (opc_scale k _).trans ?_
  rw [mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_add_one_le b₀ X) _)

theorem KR_mono {k b b' : ℕ} (h : b ≤ b') : KR k b ≤ KR k b' := by
  unfold KR; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem KR_max_le (k b₀ X : ℕ) : KR k (max b₀ X) ≤ KR k b₀ * (X + 1) ^ 53 := by
  unfold KR
  have h : (max b₀ X + 1) ^ 53 ≤ (b₀ + 1) ^ 53 * (X + 1) ^ 53 := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (max_add_one_le b₀ X) _
  generalize (9 : ℕ) ^ 53 = c
  calc 40 * c * bitsC k 0 * (max b₀ X + 1) ^ 53 ≤ 40 * c * bitsC k 0 * ((b₀ + 1) ^ 53 * (X + 1) ^ 53) :=
        Nat.mul_le_mul_left _ h
    _ = 40 * c * bitsC k 0 * (b₀ + 1) ^ 53 * (X + 1) ^ 53 := by ring

theorem opc_le_KR (k b₀ X : ℕ) : opc k (max b₀ X) ≤ KR k b₀ * (X + 1) ^ 53 := by
  refine (opc_max_le k b₀ X).trans (Nat.mul_le_mul_right _ ?_)
  unfold KR
  refine Nat.mul_le_mul_right _ ((opc_le_bitsC k 0).trans ?_)
  exact Nat.le_mul_of_pos_left _ (by positivity)

/-- Absolute cost of the Bernoulli coin. -/
theorem bernRS_cost_abs (k b₀ N D : ℕ) (hD : 0 < D) (hND : N ≤ D) :
    (bernRS.den k b₀ (bernIn N D)).cost 0 ≤ ((24 * KR k b₀ * (4 * (Nat.size D + 1) ^ 54 + 1) : ℕ) : ℝ≥0∞) := by
  refine (bernRS_impl k b₀ N D hND (le_refl 54)).2.trans ?_
  have h := bernTwin_cost N D 54 hD
  have h2 : 2 * ((Nat.size D + 1) ^ 54 + Nat.size D) ≤ 4 * (Nat.size D + 1) ^ 54 := by
    have : Nat.size D ≤ (Nat.size D + 1) ^ 54 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    omega
  calc (24 * (KR k b₀ : ℝ≥0∞)) * ((bernTwin N D).cost 54 + 1)
      ≤ 24 * (KR k b₀ : ℝ≥0∞) * (((4 * (Nat.size D + 1) ^ 54 : ℕ) : ℝ≥0∞) + 1) := by
        gcongr; exact h.trans (by exact_mod_cast h2)
    _ = _ := by push_cast; ring

/-! ### Cost -/

theorem powPost_straight : powPost.Straight := by simp [powPost, LS.Straight]

theorem powPost_steps (σ : Fin 11 → ℕ) : powPost.steps σ ≤ 20 := by
  simp only [powPost, LS.steps, LE.steps]
  split_ifs <;> simp [LS.steps, LE.steps]

theorem powPost_bm (M : ℕ) : powPost.bm M ≤ M + 1 := by
  simp only [powPost, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, Nat.size_zero, Nat.size_one]; omega

/-- States of the component have entries at most `D` or at most `s + 1`. -/
theorem msz_pow_le {D s : ℕ} (x : Fin 11 → ℕ) (hx : ∀ j, x j ≤ D ∨ x j ≤ s + 1) :
    msz x ≤ Nat.size D + Nat.size (s + 1) := by
  refine msz_le_of _ _ fun j => ?_
  rcases hx j with h | h
  · exact (Nat.size_le_size h).trans (by omega)
  · exact (Nat.size_le_size h).trans (by omega)

theorem mszOut_powE (N D s : ℕ) : mszOut fPow (powE N D (s + 1)) ≤ Nat.size (s + 1) := by
  unfold mszOut
  refine Finset.sup_le fun j _ => ?_
  split_ifs with h
  · exact Nat.zero_le _
  · obtain ⟨v, hv⟩ := j
    have h9 : 9 ≤ v := by
      by_contra hc; exact h ⟨⟨v, by omega⟩, Fin.ext rfl⟩
    have h1 : 1 ≤ Nat.size (s + 1) := Nat.size_pos.2 (by omega)
    have : v = 9 ∨ v = 10 := by omega
    rcases this with rfl | rfl
    · simp [powE]
    · simpa [powE] using h1

section Cost

variable (k b₀ N D : ℕ) (q : ℚ) (hD : 0 < D) (hND : N ≤ D) (hq : ((N : ℚ) / D) = q) (c₁ : ℕ)
  (hc₁ : Nat.size D + 1 ≤ c₁ * (bitSize q + 1))
include hD hND hq hc₁

theorem powBern_law (r : ℕ) {e : ℕ} :
    Impl ((bernRS.rename fPow).den k b₀ (powE N D r)) (bernoulli q) (powB N D r) ⊤ e := by
  refine Impl.top_of_law fun G => ?_
  rw [(RS.den_rename fPow_inj k e bernRS b₀ _).1, powE_comp,
    (bernRS_bernoulli k _ N D q hD hND hq c₁ hc₁ (e := 54) le_rfl).1]
  refine tsum_congr fun b => ?_
  rw [merge_pow]

omit hq hc₁ in
theorem powB_le (s : ℕ) (b : Bool) : ∀ j, powB N D (s + 1) b j ≤ D ∨ powB N D (s + 1) b j ≤ s + 1 := by
  intro j; fin_cases j <;> cases b <;> simp [powB, hND]

omit hq hc₁ in
theorem powNext_le (s : ℕ) (b : Bool) : ∀ j, powNext N D s b j ≤ D ∨ powNext N D s b j ≤ s + 1 := by
  intro j
  unfold powNext
  cases b with
  | false => fin_cases j <;> simp [powOut, hND]
  | true =>
    by_cases hs : s = 0
    · fin_cases j <;> simp [powOut, hND, hs]
    · fin_cases j <;> simp [powE, hND, hs] <;> omega

/-- **The cost of one round** (with the loop test). -/
theorem powRound_cost (s : ℕ) :
    (Rand.bind (powRound.den k b₀ (powE N D (s + 1))) fun σ' =>
        Rand.bind (Rand.work (condC k b₀ (.var 9) σ') 0) fun _ => Rand.pure σ').cost 0 ≤
      ((143 * KR k b₀ * (Nat.size D + Nat.size (s + 1) + 3) ^ 107 : ℕ) : ℝ≥0∞) := by
  set L := Nat.size D with hL
  set R := Nat.size (s + 1) with hR
  set B := max b₀ (L + R + 2) with hB
  have hR1 : 1 ≤ R := Nat.size_pos.2 (by omega)
  have hsupp : ∀ σ', (powRound.den k b₀ (powE N D (s + 1))).dist σ' ≠ 0 → ∃ b, σ' = powNext N D s b := by
    intro σ' hσ'
    have hl := law_powRound k b₀ N D q hD hND hq c₁ hc₁ s (fun y => if y = σ' then 1 else 0)
    classical
    rw [tsum_eq_single σ' (fun y hy => by simp [hy]), if_pos rfl, mul_one] at hl
    rw [hl] at hσ'
    obtain ⟨b, hb⟩ : ∃ b, (bernoulli q).dist b * (if powNext N D s b = σ' then (1 : ℝ≥0∞) else 0) ≠ 0 :=
      not_forall.mp (fun hn => hσ' (ENNReal.tsum_eq_zero.mpr hn))
    by_cases h : powNext N D s b = σ'
    · exact ⟨b, h.symm⟩
    · simp [h] at hb
  have hcond : ∀ b, (condC k b₀ (.var 9 : LE 11) (powNext N D s b) : ℝ≥0∞) ≤ 3 * opc k B := by
    intro b
    have hm := msz_pow_le _ (powNext_le N D hD hND s b)
    unfold condC
    simp only [LE.steps]
    exact_mod_cast Nat.mul_le_mul_left 3 (opc_mono' (by
      have := size_le_msz (powNext N D s b) 9
      simp only [bitsE, LE.mb, hB]; omega))
  rw [cost_bind]
  have hsum : ∑' σ', (powRound.den k b₀ (powE N D (s + 1))).dist σ' *
      (Rand.bind (Rand.work (condC k b₀ (.var 9) σ') 0) fun _ => Rand.pure σ').cost 0 ≤ 3 * opc k B := by
    refine tsum_le_of_supp' _ _ _ fun σ' hσ' => ?_
    rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_pure]
    simp only [zero_add, pow_zero, mul_one, add_zero]
    obtain ⟨b, rfl⟩ := hsupp σ' hσ'
    exact hcond b
  have hround : (powRound.den k b₀ (powE N D (s + 1))).cost 0 ≤
      ((24 * KR k b₀ * (R + 1) ^ 53 * (4 * (L + 1) ^ 54 + 1) : ℕ) : ℝ≥0∞) + (20 * opc k B : ℕ) := by
    rw [powRound]
    refine (RS.cost_seq_le k b₀ _ _ _ (C := ((20 * opc k B : ℕ) : ℝ≥0∞)) fun σ1 hσ1 => ?_).trans
      (add_le_add ?_ le_rfl)
    · obtain ⟨b, -, rfl⟩ := (powBern_law k b₀ N D q hD hND hq c₁ hc₁ (s + 1) (e := 0)).supp hσ1
      rw [RS.cost_det]
      have hsz : ∀ j, Nat.size (powB N D (s + 1) b j) ≤ L + R := fun j =>
        (size_le_msz _ j).trans (msz_pow_le _ (powB_le N D hD hND s b))
      have h1 := bitsS_le_of_straight (b₀ := b₀) powPost powPost_straight _ hsz
      have h2 := powPost_bm (L + R)
      exact_mod_cast Nat.mul_le_mul (powPost_steps _) (opc_mono' (by omega))
    · have hc := (RS.den_rename fPow_inj k 0 bernRS b₀ (powE N D (s + 1))).2
      rw [zero_add, powE_comp] at hc
      refine hc.trans ((bernRS_cost_abs k _ N D hD hND).trans ?_)
      have h1 : KR k (max b₀ (mszOut fPow (powE N D (s + 1)))) ≤ KR k b₀ * (R + 1) ^ 53 :=
        (KR_mono (max_le_max le_rfl (mszOut_powE N D s))).trans (KR_max_le k b₀ R)
      have h2 : 24 * KR k (max b₀ (mszOut fPow (powE N D (s + 1)))) * (4 * (L + 1) ^ 54 + 1) ≤
          24 * KR k b₀ * (R + 1) ^ 53 * (4 * (L + 1) ^ 54 + 1) := by
        rw [mul_assoc 24 (KR k b₀)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      exact_mod_cast h2
  have hob : opc k B ≤ KR k b₀ * (L + R + 3) ^ 53 := opc_le_KR k b₀ _
  have hX1 : 1 ≤ L + R + 3 := by omega
  have hfin : 24 * KR k b₀ * (R + 1) ^ 53 * (4 * (L + 1) ^ 54 + 1) + 20 * opc k B + 3 * opc k B ≤
      143 * KR k b₀ * (L + R + 3) ^ 107 := by
    have e1 : (R + 1) ^ 53 ≤ (L + R + 3) ^ 53 := Nat.pow_le_pow_left (by omega) _
    have e2 : 4 * (L + 1) ^ 54 + 1 ≤ 5 * (L + R + 3) ^ 54 := by
      have := Nat.pow_le_pow_left (show L + 1 ≤ L + R + 3 by omega) 54
      have := Nat.one_le_pow 54 (L + R + 3) (by omega)
      omega
    have e3 : (L + R + 3) ^ 53 ≤ (L + R + 3) ^ 107 := Nat.pow_le_pow_right hX1 (by norm_num)
    have e4 : (L + R + 3) ^ 53 * (L + R + 3) ^ 54 = (L + R + 3) ^ 107 := by rw [← pow_add]
    clear_value L R B
    generalize (L + R + 3) ^ 107 = P107 at *
    generalize (L + R + 3) ^ 53 = P53 at *
    generalize (L + R + 3) ^ 54 = P54 at *
    generalize (R + 1) ^ 53 = A at *
    generalize (L + 1) ^ 54 = Y at *
    generalize KR k b₀ = Kr at *
    generalize opc k B = O at *
    have f1 := Nat.mul_le_mul (Nat.mul_le_mul_left (24 * Kr) e1) e2
    have f2 := Nat.mul_le_mul_left Kr e3
    calc 24 * Kr * A * (4 * Y + 1) + 20 * O + 3 * O ≤ 24 * Kr * P53 * (5 * P54) + 23 * (Kr * P107) := by
          nlinarith
      _ = 143 * Kr * P107 := by rw [← e4]; ring
  have key := add_le_add hround hsum
  refine key.trans ?_
  clear_value L R B
  generalize 24 * KR k b₀ * (R + 1) ^ 53 * (4 * (L + 1) ^ 54 + 1) = a at hfin ⊢
  generalize opc k B = c at hfin ⊢
  generalize 143 * KR k b₀ * (L + R + 3) ^ 107 = d at hfin ⊢
  have h1 : ((a : ℝ≥0∞) + ((20 * c : ℕ) : ℝ≥0∞)) + 3 * (c : ℝ≥0∞) = ((a + 20 * c + 3 * c : ℕ) : ℝ≥0∞) := by
    push_cast; ring
  rw [h1]
  exact_mod_cast hfin

end Cost

theorem twinPowBody_cost (q : ℚ) (s e : ℕ) :
    (twinPowBody q s).cost e = (((Nat.log2 (s + 1) + 1) ^ e : ℕ) : ℝ≥0∞) + (bernoulli q).cost e := by
  rw [twinPowBody, cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_bind]
  simp [cost_pure]

theorem twinPow_cost_ge (q : ℚ) (s e : ℕ) : (twinPowBody q s).cost e ≤ (twinPow q s).cost e := by
  rw [cost_twinPow]; exact le_self_add

theorem dist_eq_of_law {α : Type} {p r : Rand α} (h : ∀ G : α → ℝ≥0∞, ∑' a, p.dist a * G a = ∑' a, r.dist a * G a)
    (a : α) : p.dist a = r.dist a := by
  classical
  have := h (fun y => if y = a then 1 else 0)
  rwa [tsum_eq_single a (fun y hy => by simp [hy]), tsum_eq_single a (fun y hy => by simp [hy]), if_pos rfl,
    mul_one, mul_one] at this

/-- The constant of `bernoulliPow`. -/
def KPow (k b₀ c₁ : ℕ) : ℕ := 143 * KR k b₀ * 2 ^ 107 * (c₁ + 3) ^ 107

section Cost2

variable (k b₀ N D : ℕ) (q : ℚ) (hD : 0 < D) (hND : N ≤ D) (hq : ((N : ℚ) / D) = q) (c₁ : ℕ)
  (hc₁ : Nat.size D + 1 ≤ c₁ * (bitSize q + 1))

include hc₁ in
/-- A polynomial of degree 107 in the sizes is paid by one round of the twin. -/
theorem pow_absorb (s : ℕ) {e : ℕ} (he : 107 ≤ e) :
    ((143 * KR k b₀ * (Nat.size D + Nat.size (s + 1) + 3) ^ 107 : ℕ) : ℝ≥0∞) ≤
      KPow k b₀ c₁ * (twinPowBody q s).cost e := by
  set L := Nat.size D with hL
  set R := Nat.size (s + 1) with hR
  have hRl : R = Nat.log2 (s + 1) + 1 := size_eq_log2 (by omega)
  have h1 := pow_add_le_two (L + 1) (R + 2) 107
  have h2 : (L + 1) ^ 107 ≤ (c₁ + 3) ^ 107 * (bitSize q + 1) ^ e := by
    calc (L + 1) ^ 107 ≤ (c₁ * (bitSize q + 1)) ^ 107 := Nat.pow_le_pow_left hc₁ _
      _ = c₁ ^ 107 * (bitSize q + 1) ^ 107 := mul_pow _ _ _
      _ ≤ (c₁ + 3) ^ 107 * (bitSize q + 1) ^ e :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) he)
  have h3 : (R + 2) ^ 107 ≤ (c₁ + 3) ^ 107 * (Nat.log2 (s + 1) + 1) ^ e := by
    calc (R + 2) ^ 107 ≤ (3 * (Nat.log2 (s + 1) + 1)) ^ 107 := Nat.pow_le_pow_left (by omega) _
      _ = 3 ^ 107 * (Nat.log2 (s + 1) + 1) ^ 107 := mul_pow _ _ _
      _ ≤ (c₁ + 3) ^ 107 * (Nat.log2 (s + 1) + 1) ^ e :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) he)
  have hN : 143 * KR k b₀ * (L + R + 3) ^ 107 ≤
      KPow k b₀ c₁ * ((Nat.log2 (s + 1) + 1) ^ e + (bitSize q + 1) ^ e) := by
    have e1 : L + R + 3 = (L + 1) + (R + 2) := by omega
    rw [e1]
    unfold KPow
    clear_value L R
    generalize (L + 1) ^ 107 = A at *
    generalize (R + 2) ^ 107 = B at *
    generalize (L + 1 + (R + 2)) ^ 107 = X at *
    generalize (c₁ + 3) ^ 107 = C at *
    generalize (bitSize q + 1) ^ e = Y₁ at *
    generalize (Nat.log2 (s + 1) + 1) ^ e = Y₂ at *
    generalize KR k b₀ = Kr
    generalize (2 : ℕ) ^ 107 = T at *
    calc 143 * Kr * X ≤ 143 * Kr * (T * (A + B)) := Nat.mul_le_mul_left _ h1
      _ ≤ 143 * Kr * (T * (C * Y₁ + C * Y₂)) := by gcongr
      _ = 143 * Kr * T * C * (Y₂ + Y₁) := by ring
  have hT := twinPowBody_cost q s e
  have hg := bernoulli_cost_ge q e
  calc ((143 * KR k b₀ * (L + R + 3) ^ 107 : ℕ) : ℝ≥0∞)
      ≤ ((KPow k b₀ c₁ * ((Nat.log2 (s + 1) + 1) ^ e + (bitSize q + 1) ^ e) : ℕ) : ℝ≥0∞) := by exact_mod_cast hN
    _ = (KPow k b₀ c₁ : ℝ≥0∞) * ((((Nat.log2 (s + 1) + 1) ^ e : ℕ) : ℝ≥0∞) + (((bitSize q + 1) ^ e : ℕ) : ℝ≥0∞)) := by
        push_cast; rfl
    _ ≤ KPow k b₀ c₁ * (twinPowBody q s).cost e := by
        rw [hT]; gcongr

include hD hND hq hc₁

theorem powStep_impl (s : ℕ) {e : ℕ} (he : 107 ≤ e) :
    Impl (Rand.bind (powRound.den k b₀ (powE N D (s + 1))) fun σ' =>
        Rand.bind (Rand.work (condC k b₀ (.var 9) σ') 0) fun _ => Rand.pure σ')
      (twinPowBody q s) (Sum.elim (fun s => powE N D (s + 1)) (powOut N D)) (KPow k b₀ c₁) e := by
  refine Impl.of_top (powStep_law k b₀ N D q hD hND hq c₁ hc₁ s) ?_
  refine (powRound_cost k b₀ N D q hD hND hq c₁ hc₁ s).trans ((pow_absorb k b₀ D q c₁ hc₁ s he).trans ?_)
  gcongr; exact le_self_add

omit hq hc₁ in
theorem opc_powE_le (s : ℕ) :
    opc k (bitsE b₀ (.var 9 : LE 11) (powE N D (s + 1))) ≤ KR k b₀ * (Nat.size D + Nat.size (s + 1) + 3) ^ 53 := by
  refine (opc_mono' ?_).trans (opc_le_KR k b₀ (Nat.size D + Nat.size (s + 1) + 2))
  have hm := msz_pow_le (D := D) (s := s) (powE N D (s + 1)) (fun j => by fin_cases j <;> simp [powE, hND])
  have := size_le_msz (powE N D (s + 1)) 9
  simp only [bitsE, LE.mb]
  have h1 : 1 ≤ Nat.size (s + 1) := Nat.size_pos.2 (by omega)
  omega

theorem powLoop_cost (s : ℕ) {e : ℕ} (he : 107 ≤ e) :
    (Rand.iter (powE N D (s + 1)) (loopBodyD k b₀ (.var 9) (powRound.den k b₀))).cost 0 ≤
      2 * ((KPow k b₀ c₁ : ℝ≥0∞) + KPow k b₀ c₁) * ((twinPow q s).cost e + 1) +
        2 * (opc k (max b₀ (Nat.size D + 1)) : ℝ≥0∞) := by
  refine RS.loop_cost_le (e := e) k b₀ (.var 9) powRound (twinPowBody q) (fun s => powE N D (s + 1)) (powOut N D)
    (fun σ => σ 9 - 1) (fun s => by simp [powE]) (fun σ => decide (σ 10 = 1)) (fun b => by cases b <;> simp [powOut])
    (fun s => by simp [LE.eval, powE]) (fun b => by simp [LE.eval, powOut]) (KPow k b₀ c₁) (KPow k b₀ c₁) _
    (fun s => powStep_impl k b₀ N D q hD hND hq c₁ hc₁ s he) (fun s => ?_) (fun b => ?_) (fun s => ?_) s
  · have h1 := opc_powE_le k b₀ N D hD hND s
    have h2 : 2 * opc k (bitsE b₀ (.var 9 : LE 11) (powE N D (s + 1))) ≤
        143 * KR k b₀ * (Nat.size D + Nat.size (s + 1) + 3) ^ 107 := by
      have e3 : (Nat.size D + Nat.size (s + 1) + 3) ^ 53 ≤ (Nat.size D + Nat.size (s + 1) + 3) ^ 107 :=
        Nat.pow_le_pow_right (by omega) (by norm_num)
      generalize (Nat.size D + Nat.size (s + 1) + 3) ^ 53 = P at *
      generalize (Nat.size D + Nat.size (s + 1) + 3) ^ 107 = P' at *
      have := Nat.mul_le_mul_left (KR k b₀) e3
      nlinarith
    calc (2 : ℝ≥0∞) * (opc k (bitsE b₀ (.var 9 : LE 11) (powE N D (s + 1))) : ℝ≥0∞)
        ≤ ((143 * KR k b₀ * (Nat.size D + Nat.size (s + 1) + 3) ^ 107 : ℕ) : ℝ≥0∞) := by exact_mod_cast h2
      _ ≤ KPow k b₀ c₁ * (twinPowBody q s).cost e := pow_absorb k b₀ D q c₁ hc₁ s he
      _ ≤ KPow k b₀ c₁ * ((twinPowBody q s).cost e + 1) := by gcongr; exact le_self_add
  · have hm : msz (powOut N D b) ≤ Nat.size D + 1 := msz_le_of _ _ fun j => by
      fin_cases j <;> cases b <;> simp [powOut] <;> exact (Nat.size_le_size hND).trans (by omega)
    have : opc k (bitsE b₀ (.var 9 : LE 11) (powOut N D b)) ≤ opc k (max b₀ (Nat.size D + 1)) := by
      refine opc_mono' ?_
      have := size_le_msz (powOut N D b) 9
      simp only [bitsE, LE.mb]
      omega
    gcongr
  · rw [twinPowBody_cost]
    refine le_trans ?_ le_self_add
    exact_mod_cast Nat.one_le_pow _ _ (by omega)

end Cost2

section Main

variable (k b₀ N D : ℕ) (q : ℚ) (hD : 0 < D) (hND : N ≤ D) (hq : ((N : ℚ) / D) = q) (c₁ : ℕ)
  (hc₁ : Nat.size D + 1 ≤ c₁ * (bitSize q + 1))

omit hq hc₁ in
include hD hND in
theorem powInit_cost (s : ℕ) :
    ((RS.det (LS.assign 10 (.const 1) : LS 11)).den k b₀ (powIn N D (s + 1))).cost 0 ≤
      ((3 * (KR k b₀ * (Nat.size D + Nat.size (s + 1) + 3) ^ 53) : ℕ) : ℝ≥0∞) := by
  rw [RS.cost_det]
  have hsz : ∀ j, Nat.size (powIn N D (s + 1) j) ≤ Nat.size D + Nat.size (s + 1) := fun j =>
    (size_le_msz _ j).trans (msz_pow_le (D := D) (s := s) _ (fun j => by fin_cases j <;> simp [powIn, hND]))
  have h1 := bitsS_le_of_straight (b₀ := b₀) (LS.assign 10 (.const 1) : LS 11) (by simp [LS.Straight]) _ hsz
  have h2 : (LS.assign 10 (.const 1) : LS 11).bm (Nat.size D + Nat.size (s + 1)) ≤
      Nat.size D + Nat.size (s + 1) + 1 := by
    simp only [LS.bm, LE.bm, Nat.size_one]; omega
  have h3 : (LS.assign 10 (.const 1) : LS 11).steps (powIn N D (s + 1)) ≤ 3 := by simp [LS.steps, LE.steps]
  have h4 := opc_le_KR k b₀ (Nat.size D + Nat.size (s + 1) + 2)
  have h5 : opc k (bitsS b₀ (LS.assign 10 (.const 1)) (powIn N D (s + 1))) ≤
      opc k (max b₀ (Nat.size D + Nat.size (s + 1) + 2)) := opc_mono' (by omega)
  exact_mod_cast Nat.mul_le_mul h3 (h5.trans h4)

omit hq hc₁ in
include hD hND in
theorem powCond_le (s : ℕ) :
    condC k b₀ (.var 9 : LE 11) (powE N D (s + 1)) ≤ 3 * (KR k b₀ * (Nat.size D + Nat.size (s + 1) + 3) ^ 53) := by
  unfold condC
  simp only [LE.steps]
  exact Nat.mul_le_mul_left 3 (opc_powE_le k b₀ N D hD hND s)

theorem powExit_le (s : ℕ) :
    opc k (max b₀ (Nat.size D + 1)) ≤ KR k b₀ * (Nat.size D + Nat.size (s + 1) + 3) ^ 53 :=
  (opc_le_KR k b₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem small_absorb (X : ℕ) (hX : 1 ≤ X) : 8 * (KR k b₀ * X ^ 53) ≤ 143 * KR k b₀ * X ^ 107 := by
  have e3 : X ^ 53 ≤ X ^ 107 := Nat.pow_le_pow_right hX (by norm_num)
  generalize X ^ 53 = P at *
  generalize X ^ 107 = P' at *
  have := Nat.mul_le_mul_left (KR k b₀) e3
  nlinarith

include hD hND hq hc₁

/-- **`powRS` implements its twin.** -/
theorem powRS_impl (s : ℕ) {e : ℕ} (he : 107 ≤ e) :
    Impl (powRS.den k b₀ (powIn N D (s + 1))) (twinPow q s) (powOut N D) (5 * KPow k b₀ c₁) e := by
  have hlaw : Impl (powRS.den k b₀ (powIn N D (s + 1))) (twinPow q s) (powOut N D) ⊤ e := by
    refine Impl.top_of_law fun G => ?_
    rw [powRS, RS.den, tsum_bind, RS.den, tsum_work, tsum_rpure, exec_powInit, RS.den, tsum_work,
      (powLoop_law k b₀ N D q hD hND hq c₁ hc₁ s (e := e)).1]
  refine Impl.of_top hlaw ?_
  have hX : 1 ≤ Nat.size D + Nat.size (s + 1) + 3 := by omega
  have hsmall : ((8 * (KR k b₀ * (Nat.size D + Nat.size (s + 1) + 3) ^ 53) : ℕ) : ℝ≥0∞) ≤
      KPow k b₀ c₁ * (twinPow q s).cost e :=
    ((Nat.cast_le.2 (small_absorb k b₀ _ hX)).trans (pow_absorb k b₀ D q c₁ hc₁ s he)).trans
      (by gcongr; exact twinPow_cost_ge q s e)
  have hloop := powLoop_cost k b₀ N D q hD hND hq c₁ hc₁ s he
  have hcond := powCond_le k b₀ N D hD hND s
  have hexit := powExit_le k b₀ D s
  have hinit := powInit_cost k b₀ N D hD hND s
  generalize KR k b₀ * (Nat.size D + Nat.size (s + 1) + 3) ^ 53 = A at hsmall hcond hexit hinit
  generalize (twinPow q s).cost e = T at hsmall hloop
  rw [powRS]
  refine (RS.cost_seq_le k b₀ _ _ _ (C := ((3 * A : ℕ) : ℝ≥0∞) +
      (2 * ((KPow k b₀ c₁ : ℝ≥0∞) + KPow k b₀ c₁) * (T + 1) + 2 * (A : ℝ≥0∞))) fun σ1 hσ1 => ?_).trans ?_
  · rw [RS.dist_det _ _ _ _ _ hσ1, exec_powInit, RS.den, Rand.cost_bind_work]
    simp only [pow_zero, mul_one]
    refine add_le_add (by exact_mod_cast hcond) (hloop.trans (add_le_add le_rfl ?_))
    have hx : (opc k (max b₀ (Nat.size D + 1)) : ℝ≥0∞) ≤ A := by exact_mod_cast hexit
    gcongr
  · have h5 : ((3 * A : ℕ) : ℝ≥0∞) + (((3 * A : ℕ) : ℝ≥0∞) +
        (2 * ((KPow k b₀ c₁ : ℝ≥0∞) + KPow k b₀ c₁) * (T + 1) + 2 * (A : ℝ≥0∞))) =
        ((8 * A : ℕ) : ℝ≥0∞) + 4 * KPow k b₀ c₁ * (T + 1) := by
      push_cast; ring
    calc _ ≤ ((3 * A : ℕ) : ℝ≥0∞) + (((3 * A : ℕ) : ℝ≥0∞) +
          (2 * ((KPow k b₀ c₁ : ℝ≥0∞) + KPow k b₀ c₁) * (T + 1) + 2 * (A : ℝ≥0∞))) := add_le_add hinit le_rfl
      _ = ((8 * A : ℕ) : ℝ≥0∞) + 4 * KPow k b₀ c₁ * (T + 1) := h5
      _ ≤ KPow k b₀ c₁ * T + 4 * KPow k b₀ c₁ * (T + 1) := by gcongr
      _ ≤ 5 * KPow k b₀ c₁ * (T + 1) := by
          have : (KPow k b₀ c₁ : ℝ≥0∞) * T ≤ KPow k b₀ c₁ * (T + 1) := by gcongr; exact le_self_add
          calc (KPow k b₀ c₁ : ℝ≥0∞) * T + 4 * KPow k b₀ c₁ * (T + 1)
              ≤ KPow k b₀ c₁ * (T + 1) + 4 * KPow k b₀ c₁ * (T + 1) := add_le_add this le_rfl
            _ = 5 * KPow k b₀ c₁ * (T + 1) := by ring

/-- **`powRS` implements `Rand.bernoulliPow q i`** for `i ≥ 1`, when `N / D = q` and `D` has at most
`c₁ (bitSize q + 1)` bits. -/
theorem powRS_bernoulliPow (i : ℕ) (hi : 1 ≤ i) {e : ℕ} (he : 107 ≤ e) :
    Impl (powRS.den k b₀ (powIn N D i)) (bernoulliPow q i) (powOut N D) (5 * KPow k b₀ c₁ * (1 + 1)) e := by
  obtain ⟨s, rfl⟩ : ∃ s, i = s + 1 := ⟨i - 1, by omega⟩
  refine Impl.trans_law (powRS_impl k b₀ N D q hD hND hq c₁ hc₁ s he)
    (fun b => dist_eq_of_law (twinPow_law q s) b) ?_
  rw [twinPow_cost, one_mul]
  exact le_self_add

end Main

end Comp

end

end RM

end RegularSampling
