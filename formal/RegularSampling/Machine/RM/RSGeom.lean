/-
  M5, random LOOP components: geometric draws (`Rand.geometric a`, trials up to the first success).

  Layout (`Fin 11`) as in `RSPow`: variables 0–8 are the Bernoulli coin's, 9 is the counter `g`, 10 the loop flag.
  Each round flips the coin; on heads it clears the flag (the result is `g`), on tails it increments `g`. The rounds
  match `geomBody` one for one, so no twin is needed. The final loop test reads a state holding the result, so its
  cost is charged to the exiting round (`RS.loop_cost_le_x`). `geomRS_geometric`: the program implements
  `Rand.geometric a` with a constant polynomial in the ambient bound, for `e ≥ 107`.
-/
import RegularSampling.Machine.RM.RSPow
import RegularSampling.Prob.FactoryCost

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

namespace Comp

/-! ### The program -/

/-- If the coin is heads, clear the flag; else `g := g + 1`. Clear the coin. -/
def geomPost : LS 11 :=
  .seq (.ite (.var 3) (.assign 10 (.const 0)) (.assign 9 (.bin .add (.var 9) (.const 1)))) (.assign 3 (.const 0))

def geomRound : RS 11 := .seq (bernRS.rename fPow) (.det geomPost)

/-- **Geometric(a)**: `g := 1`, flag := 1, then rounds while the flag is set. -/
def geomRS : RS 11 := .seq (.det (.seq (.assign 9 (.const 1)) (.assign 10 (.const 1)))) (.loop (.var 10) geomRound)

def geomIn (N D : ℕ) : Fin 11 → ℕ := ![N, D, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def geomE (N D g : ℕ) : Fin 11 → ℕ := ![N, D, 0, 0, 0, 0, 0, 0, 0, g, 1]

def geomOut (N D g : ℕ) : Fin 11 → ℕ := ![N, D, 0, 0, 0, 0, 0, 0, 0, g, 0]

def geomB (N D g : ℕ) (b : Bool) : Fin 11 → ℕ := ![N, D, 0, b.toNat, 0, 0, 0, 0, 0, g, 1]

/-- The state after a round. -/
def geomNext (N D g : ℕ) (b : Bool) : Fin 11 → ℕ := if b then geomOut N D g else geomE N D (g + 1)

theorem exec_geomInit (N D : ℕ) :
    (LS.seq (.assign 9 (.const 1)) (.assign 10 (.const 1)) : LS 11).exec (geomIn N D) = geomE N D 1 := by
  funext j; fin_cases j <;> simp [LS.exec, LE.eval, geomIn, geomE, Function.update_apply]

theorem geomE_comp (N D g : ℕ) : geomE N D g ∘ fPow = bernIn N D := by
  funext j; fin_cases j <;> rfl

theorem merge_geom (N D g : ℕ) (b : Bool) : merge fPow (geomE N D g) (bernOut N D b) = geomB N D g b := by
  funext j; rw [merge_fPow]; fin_cases j <;> simp [bernOut, geomE, geomB]

theorem exec_geomPost (N D g : ℕ) (b : Bool) : geomPost.exec (geomB N D g b) = geomNext N D g b := by
  funext j
  cases b with
  | false => fin_cases j <;> simp [geomPost, LS.exec, LE.eval, BOp.f, geomB, geomNext, geomE, Function.update_apply]
  | true => fin_cases j <;> simp [geomPost, LS.exec, LE.eval, BOp.f, geomB, geomNext, geomOut, Function.update_apply]

/-! ### Law -/

section Law

variable (k b₀ N D : ℕ) (q : ℚ) (hD : 0 < D) (hND : N ≤ D) (hq : ((N : ℚ) / D) = q) (c₁ : ℕ)
  (hc₁ : Nat.size D + 1 ≤ c₁ * (bitSize q + 1))
include hD hND hq hc₁

theorem law_geomRound (g : ℕ) (G : (Fin 11 → ℕ) → ℝ≥0∞) :
    ∑' σ', (geomRound.den k b₀ (geomE N D g)).dist σ' * G σ' =
      ∑' b, (bernoulli q).dist b * G (geomNext N D g b) := by
  rw [geomRound, RS.den, tsum_bind, (RS.den_rename fPow_inj k 54 bernRS b₀ _).1, geomE_comp,
    (bernRS_bernoulli k _ N D q hD hND hq c₁ hc₁ (e := 54) le_rfl).1]
  refine tsum_congr fun b => ?_
  congr 1
  rw [merge_geom, RS.den, tsum_work, tsum_rpure, exec_geomPost]

theorem geomStep_law (g : ℕ) {e : ℕ} :
    Impl (Rand.bind (geomRound.den k b₀ (geomE N D g)) fun σ' =>
        Rand.bind (Rand.work (condC k b₀ (.var 10) σ') 0) fun _ => Rand.pure σ')
      (geomBody q g) (Sum.elim (geomE N D) (geomOut N D)) ⊤ e := by
  refine Impl.top_of_law fun G => ?_
  rw [tsum_bind]
  simp_rw [tsum_work, tsum_rpure]
  rw [law_geomRound k b₀ N D q hD hND hq c₁ hc₁, geomBody, tsum_work, tsum_bind]
  refine tsum_congr fun b => ?_
  rw [tsum_rpure]
  cases b <;> rfl

theorem geomBern_law (g : ℕ) {e : ℕ} :
    Impl ((bernRS.rename fPow).den k b₀ (geomE N D g)) (bernoulli q) (geomB N D g) ⊤ e := by
  refine Impl.top_of_law fun G => ?_
  rw [(RS.den_rename fPow_inj k e bernRS b₀ _).1, geomE_comp,
    (bernRS_bernoulli k _ N D q hD hND hq c₁ hc₁ (e := 54) le_rfl).1]
  refine tsum_congr fun b => ?_
  rw [merge_geom]

theorem geomLoop_law {e : ℕ} :
    Impl (Rand.iter (geomE N D 1) (loopBodyD k b₀ (.var 10) (geomRound.den k b₀))) (geometric q)
      (geomOut N D) ⊤ e := by
  have h := RS.impl_loop (e := e) k b₀ (.var 10) geomRound (geomBody q)
    (geomE N D) (geomOut N D) (fun σ => σ 9) (fun g => by simp [geomE])
    (fun σ => σ 9) (fun g => by simp [geomOut])
    (fun g => by simp [LE.eval, geomE]) (fun g => by simp [LE.eval, geomOut]) ⊤ ⊤ ⊤
    (fun g => geomStep_law k b₀ N D q hD hND hq c₁ hc₁ g) (fun _ => by simp [ENNReal.top_mul]) (fun _ => le_top)
    (fun g => by
      rw [geomBody_cost]
      refine le_trans ?_ le_self_add
      exact_mod_cast Nat.one_le_pow _ _ (by omega)) 1
  refine Impl.top_of_law fun G => ?_
  rw [h.1 G]
  rfl

end Law

/-! ### Cost -/

theorem geomPost_straight : geomPost.Straight := by simp [geomPost, LS.Straight]

theorem geomPost_steps (σ : Fin 11 → ℕ) : geomPost.steps σ ≤ 20 := by
  simp only [geomPost, LS.steps, LE.steps]
  split_ifs <;> simp [LS.steps, LE.steps]

theorem geomPost_bm (M : ℕ) : geomPost.bm M ≤ M + 2 := by
  simp only [geomPost, LS.bm, LE.bm, LE.bb, BOp.bb, Nat.size_zero, Nat.size_one]; omega

theorem mszOut_geomE (N D g : ℕ) : mszOut fPow (geomE N D g) ≤ Nat.size (g + 1) := by
  unfold mszOut
  refine Finset.sup_le fun j _ => ?_
  split_ifs with h
  · exact Nat.zero_le _
  · obtain ⟨v, hv⟩ := j
    have h9 : 9 ≤ v := by
      by_contra hc; exact h ⟨⟨v, by omega⟩, Fin.ext rfl⟩
    have h1 : 1 ≤ Nat.size (g + 1) := Nat.size_pos.2 (by omega)
    have : v = 9 ∨ v = 10 := by omega
    rcases this with rfl | rfl
    · simpa [geomE] using Nat.size_le_size (Nat.le_succ g)
    · simpa [geomE] using h1

theorem size_succ_le_log (g : ℕ) : Nat.size (g + 1) + 2 ≤ 4 * (Nat.log2 g + 1) := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · simp
  · have h1 : Nat.size (g + 1) ≤ Nat.size g + 1 := by
      refine Nat.size_le.2 ?_
      have := Nat.lt_size_self g
      rw [pow_succ]; omega
    rw [size_eq_log2 hg.ne'] at h1
    omega

section Cost

variable (k b₀ N D : ℕ) (q : ℚ) (hD : 0 < D) (hND : N ≤ D) (hq : ((N : ℚ) / D) = q) (c₁ : ℕ)
  (hc₁ : Nat.size D + 1 ≤ c₁ * (bitSize q + 1))

omit hq hc₁ in
include hD hND in
theorem geomB_le (g : ℕ) (b : Bool) : ∀ j, geomB N D g b j ≤ D ∨ geomB N D g b j ≤ g + 1 := by
  intro j; fin_cases j <;> cases b <;> simp [geomB, hND] <;> omega

omit hq hc₁ in
include hD hND in
theorem geomNext_le (g : ℕ) (b : Bool) : ∀ j, geomNext N D g b j ≤ D ∨ geomNext N D g b j ≤ g + 1 := by
  intro j
  unfold geomNext
  cases b with
  | false => fin_cases j <;> simp [geomE, hND] <;> omega
  | true => fin_cases j <;> simp [geomOut, hND] <;> omega

omit hq hc₁ in
include hD hND in
theorem geomE_le (g : ℕ) : ∀ j, geomE N D g j ≤ D ∨ geomE N D g j ≤ g + 1 := by
  intro j; fin_cases j <;> simp [geomE, hND] <;> omega

include hD hND hq hc₁

/-- **The cost of one round** (with the loop test). -/
theorem geomRound_cost (g : ℕ) :
    (Rand.bind (geomRound.den k b₀ (geomE N D g)) fun σ' =>
        Rand.bind (Rand.work (condC k b₀ (.var 10) σ') 0) fun _ => Rand.pure σ').cost 0 ≤
      ((143 * KR k b₀ * (Nat.size D + Nat.size (g + 1) + 3) ^ 107 : ℕ) : ℝ≥0∞) := by
  have hR1 : 1 ≤ Nat.size (g + 1) := Nat.size_pos.2 (by omega)
  have hsupp : ∀ σ', (geomRound.den k b₀ (geomE N D g)).dist σ' ≠ 0 → ∃ b, σ' = geomNext N D g b := by
    intro σ' hσ'
    have hl := law_geomRound k b₀ N D q hD hND hq c₁ hc₁ g (fun y => if y = σ' then 1 else 0)
    classical
    rw [tsum_eq_single σ' (fun y hy => by simp [hy]), if_pos rfl, mul_one] at hl
    rw [hl] at hσ'
    obtain ⟨b, hb⟩ : ∃ b, (bernoulli q).dist b * (if geomNext N D g b = σ' then (1 : ℝ≥0∞) else 0) ≠ 0 :=
      not_forall.mp (fun hn => hσ' (ENNReal.tsum_eq_zero.mpr hn))
    by_cases h : geomNext N D g b = σ'
    · exact ⟨b, h.symm⟩
    · simp [h] at hb
  have hcond : ∀ b, (condC k b₀ (.var 10 : LE 11) (geomNext N D g b) : ℝ≥0∞) ≤
      3 * opc k (max b₀ (Nat.size D + Nat.size (g + 1) + 2)) := by
    intro b
    have hm := msz_pow_le (D := D) (s := g) _ (geomNext_le N D hD hND g b)
    unfold condC
    simp only [LE.steps]
    exact_mod_cast Nat.mul_le_mul_left 3 (opc_mono' (by
      have := size_le_msz (geomNext N D g b) 10
      simp only [bitsE, LE.mb]; omega))
  rw [cost_bind]
  have hsum : ∑' σ', (geomRound.den k b₀ (geomE N D g)).dist σ' *
      (Rand.bind (Rand.work (condC k b₀ (.var 10) σ') 0) fun _ => Rand.pure σ').cost 0 ≤
        3 * opc k (max b₀ (Nat.size D + Nat.size (g + 1) + 2)) := by
    refine tsum_le_of_supp' _ _ _ fun σ' hσ' => ?_
    rw [cost_bind, cost_work, tsum_unit, dist_work, one_mul, cost_pure]
    simp only [zero_add, pow_zero, mul_one, add_zero]
    obtain ⟨b, rfl⟩ := hsupp σ' hσ'
    exact hcond b
  have hround : (geomRound.den k b₀ (geomE N D g)).cost 0 ≤
      ((24 * KR k b₀ * (Nat.size (g + 1) + 1) ^ 53 * (4 * (Nat.size D + 1) ^ 54 + 1) : ℕ) : ℝ≥0∞) +
        (20 * opc k (max b₀ (Nat.size D + Nat.size (g + 1) + 2)) : ℕ) := by
    rw [geomRound]
    refine (RS.cost_seq_le k b₀ _ _ _ (C := ((20 * opc k (max b₀ (Nat.size D + Nat.size (g + 1) + 2)) : ℕ) :
      ℝ≥0∞)) fun σ1 hσ1 => ?_).trans (add_le_add ?_ le_rfl)
    · obtain ⟨b, -, rfl⟩ := (geomBern_law k b₀ N D q hD hND hq c₁ hc₁ g (e := 0)).supp hσ1
      rw [RS.cost_det]
      have hsz : ∀ j, Nat.size (geomB N D g b j) ≤ Nat.size D + Nat.size (g + 1) := fun j =>
        (size_le_msz _ j).trans (msz_pow_le (D := D) (s := g) _ (geomB_le N D hD hND g b))
      have h1 := bitsS_le_of_straight (b₀ := b₀) geomPost geomPost_straight _ hsz
      have h2 := geomPost_bm (Nat.size D + Nat.size (g + 1))
      exact_mod_cast Nat.mul_le_mul (geomPost_steps _) (opc_mono' (by omega))
    · have hc := (RS.den_rename fPow_inj k 0 bernRS b₀ (geomE N D g)).2
      rw [zero_add, geomE_comp] at hc
      refine hc.trans ((bernRS_cost_abs k _ N D hD hND).trans ?_)
      have h1 : KR k (max b₀ (mszOut fPow (geomE N D g))) ≤ KR k b₀ * (Nat.size (g + 1) + 1) ^ 53 :=
        (KR_mono (max_le_max le_rfl (mszOut_geomE N D g))).trans (KR_max_le k b₀ _)
      have h2 : 24 * KR k (max b₀ (mszOut fPow (geomE N D g))) * (4 * (Nat.size D + 1) ^ 54 + 1) ≤
          24 * KR k b₀ * (Nat.size (g + 1) + 1) ^ 53 * (4 * (Nat.size D + 1) ^ 54 + 1) := by
        rw [mul_assoc 24 (KR k b₀)]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
      exact_mod_cast h2
  have hob : opc k (max b₀ (Nat.size D + Nat.size (g + 1) + 2)) ≤
      KR k b₀ * (Nat.size D + Nat.size (g + 1) + 3) ^ 53 := opc_le_KR k b₀ _
  have hfin : 24 * KR k b₀ * (Nat.size (g + 1) + 1) ^ 53 * (4 * (Nat.size D + 1) ^ 54 + 1) +
      20 * opc k (max b₀ (Nat.size D + Nat.size (g + 1) + 2)) +
      3 * opc k (max b₀ (Nat.size D + Nat.size (g + 1) + 2)) ≤
      143 * KR k b₀ * (Nat.size D + Nat.size (g + 1) + 3) ^ 107 := by
    have e1 : (Nat.size (g + 1) + 1) ^ 53 ≤ (Nat.size D + Nat.size (g + 1) + 3) ^ 53 :=
      Nat.pow_le_pow_left (by omega) _
    have e2 : 4 * (Nat.size D + 1) ^ 54 + 1 ≤ 5 * (Nat.size D + Nat.size (g + 1) + 3) ^ 54 := by
      have := Nat.pow_le_pow_left (show Nat.size D + 1 ≤ Nat.size D + Nat.size (g + 1) + 3 by omega) 54
      have := Nat.one_le_pow 54 (Nat.size D + Nat.size (g + 1) + 3) (by omega)
      omega
    have e3 : (Nat.size D + Nat.size (g + 1) + 3) ^ 53 ≤ (Nat.size D + Nat.size (g + 1) + 3) ^ 107 :=
      Nat.pow_le_pow_right (by omega) (by norm_num)
    have e4 : (Nat.size D + Nat.size (g + 1) + 3) ^ 53 * (Nat.size D + Nat.size (g + 1) + 3) ^ 54 =
        (Nat.size D + Nat.size (g + 1) + 3) ^ 107 := by rw [← pow_add]
    generalize (Nat.size D + Nat.size (g + 1) + 3) ^ 107 = P107 at *
    generalize (Nat.size D + Nat.size (g + 1) + 3) ^ 53 = P53 at *
    generalize (Nat.size D + Nat.size (g + 1) + 3) ^ 54 = P54 at *
    generalize (Nat.size (g + 1) + 1) ^ 53 = A at *
    generalize (Nat.size D + 1) ^ 54 = Y at *
    generalize KR k b₀ = Kr at *
    generalize opc k (max b₀ (Nat.size D + Nat.size (g + 1) + 2)) = O at *
    have f1 := Nat.mul_le_mul (Nat.mul_le_mul_left (24 * Kr) e1) e2
    have f2 := Nat.mul_le_mul_left Kr e3
    calc 24 * Kr * A * (4 * Y + 1) + 20 * O + 3 * O ≤ 24 * Kr * P53 * (5 * P54) + 23 * (Kr * P107) := by
          nlinarith
      _ = 143 * Kr * P107 := by rw [← e4]; ring
  have key := add_le_add hround hsum
  refine key.trans ?_
  generalize 24 * KR k b₀ * (Nat.size (g + 1) + 1) ^ 53 * (4 * (Nat.size D + 1) ^ 54 + 1) = a at hfin ⊢
  generalize opc k (max b₀ (Nat.size D + Nat.size (g + 1) + 2)) = c at hfin ⊢
  generalize 143 * KR k b₀ * (Nat.size D + Nat.size (g + 1) + 3) ^ 107 = d at hfin ⊢
  have h1 : ((a : ℝ≥0∞) + ((20 * c : ℕ) : ℝ≥0∞)) + 3 * (c : ℝ≥0∞) = ((a + 20 * c + 3 * c : ℕ) : ℝ≥0∞) := by
    push_cast; ring
  rw [h1]
  exact_mod_cast hfin

end Cost

/-- The constant of the geometric draw. -/
def KGeom (k b₀ c₁ : ℕ) : ℕ := 143 * KR k b₀ * 2 ^ 107 * (c₁ + 4) ^ 107

section Cost2

variable (k b₀ N D : ℕ) (q : ℚ) (hD : 0 < D) (hND : N ≤ D) (hq : ((N : ℚ) / D) = q) (c₁ : ℕ)
  (hc₁ : Nat.size D + 1 ≤ c₁ * (bitSize q + 1))

include hc₁ in
/-- A polynomial of degree 107 in the sizes is paid by one round of `geometric`. -/
theorem geom_absorb (g : ℕ) {e : ℕ} (he : 107 ≤ e) :
    ((143 * KR k b₀ * (Nat.size D + Nat.size (g + 1) + 3) ^ 107 : ℕ) : ℝ≥0∞) ≤
      KGeom k b₀ c₁ * (geomBody q g).cost e := by
  have h1 := pow_add_le_two (Nat.size D + 1) (Nat.size (g + 1) + 2) 107
  have h2 : (Nat.size D + 1) ^ 107 ≤ (c₁ + 4) ^ 107 * (bitSize q + 1) ^ e := by
    calc (Nat.size D + 1) ^ 107 ≤ (c₁ * (bitSize q + 1)) ^ 107 := Nat.pow_le_pow_left hc₁ _
      _ = c₁ ^ 107 * (bitSize q + 1) ^ 107 := mul_pow _ _ _
      _ ≤ (c₁ + 4) ^ 107 * (bitSize q + 1) ^ e :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) he)
  have h3 : (Nat.size (g + 1) + 2) ^ 107 ≤ (c₁ + 4) ^ 107 * (Nat.log2 g + 1) ^ e := by
    calc (Nat.size (g + 1) + 2) ^ 107 ≤ (4 * (Nat.log2 g + 1)) ^ 107 :=
          Nat.pow_le_pow_left (size_succ_le_log g) _
      _ = 4 ^ 107 * (Nat.log2 g + 1) ^ 107 := mul_pow _ _ _
      _ ≤ (c₁ + 4) ^ 107 * (Nat.log2 g + 1) ^ e :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) he)
  have hN : 143 * KR k b₀ * (Nat.size D + Nat.size (g + 1) + 3) ^ 107 ≤
      KGeom k b₀ c₁ * ((Nat.log2 g + 1) ^ e + (bitSize q + 1) ^ e) := by
    have e1 : Nat.size D + Nat.size (g + 1) + 3 = (Nat.size D + 1) + (Nat.size (g + 1) + 2) := by omega
    rw [e1]
    unfold KGeom
    generalize (Nat.size D + 1) ^ 107 = A at *
    generalize (Nat.size (g + 1) + 2) ^ 107 = B at *
    generalize (Nat.size D + 1 + (Nat.size (g + 1) + 2)) ^ 107 = X at *
    generalize (c₁ + 4) ^ 107 = C at *
    generalize (bitSize q + 1) ^ e = Y₁ at *
    generalize (Nat.log2 g + 1) ^ e = Y₂ at *
    generalize KR k b₀ = Kr
    generalize (2 : ℕ) ^ 107 = T at *
    calc 143 * Kr * X ≤ 143 * Kr * (T * (A + B)) := Nat.mul_le_mul_left _ h1
      _ ≤ 143 * Kr * (T * (C * Y₁ + C * Y₂)) := by gcongr
      _ = 143 * Kr * T * C * (Y₂ + Y₁) := by ring
  have hT := geomBody_cost e q g
  have hg := bernoulli_cost_ge q e
  calc ((143 * KR k b₀ * (Nat.size D + Nat.size (g + 1) + 3) ^ 107 : ℕ) : ℝ≥0∞)
      ≤ ((KGeom k b₀ c₁ * ((Nat.log2 g + 1) ^ e + (bitSize q + 1) ^ e) : ℕ) : ℝ≥0∞) := by exact_mod_cast hN
    _ = (KGeom k b₀ c₁ : ℝ≥0∞) * ((((Nat.log2 g + 1) ^ e : ℕ) : ℝ≥0∞) + (((bitSize q + 1) ^ e : ℕ) : ℝ≥0∞)) := by
        push_cast; rfl
    _ ≤ KGeom k b₀ c₁ * (geomBody q g).cost e := by
        rw [hT]; gcongr

include hD hND hq hc₁

theorem geomStep_impl (g : ℕ) {e : ℕ} (he : 107 ≤ e) :
    Impl (Rand.bind (geomRound.den k b₀ (geomE N D g)) fun σ' =>
        Rand.bind (Rand.work (condC k b₀ (.var 10) σ') 0) fun _ => Rand.pure σ')
      (geomBody q g) (Sum.elim (geomE N D) (geomOut N D)) (KGeom k b₀ c₁) e := by
  refine Impl.of_top (geomStep_law k b₀ N D q hD hND hq c₁ hc₁ g) ?_
  refine (geomRound_cost k b₀ N D q hD hND hq c₁ hc₁ g).trans ((geom_absorb k b₀ D q c₁ hc₁ g he).trans ?_)
  gcongr; exact le_self_add

omit hq hc₁ in
theorem opc_geom_le (g : ℕ) (x : Fin 11 → ℕ) (hx : ∀ j, x j ≤ D ∨ x j ≤ g + 1) (c : LE 11)
    (hc : c.mb x ≤ msz x) :
    opc k (bitsE b₀ c x) ≤ KR k b₀ * (Nat.size D + Nat.size (g + 1) + 3) ^ 53 := by
  refine (opc_mono' ?_).trans (opc_le_KR k b₀ (Nat.size D + Nat.size (g + 1) + 2))
  have hm := msz_pow_le (D := D) (s := g) x hx
  have h1 : 1 ≤ Nat.size (g + 1) := Nat.size_pos.2 (by omega)
  simp only [bitsE]
  omega

theorem small_geom (g : ℕ) {e : ℕ} (he : 107 ≤ e) :
    ((2 * (KR k b₀ * (Nat.size D + Nat.size (g + 1) + 3) ^ 53) : ℕ) : ℝ≥0∞) ≤
      KGeom k b₀ c₁ * (geomBody q g).cost e := by
  refine le_trans ?_ (geom_absorb k b₀ D q c₁ hc₁ g he)
  have hX : 1 ≤ Nat.size D + Nat.size (g + 1) + 3 := by omega
  have := small_absorb k b₀ _ hX
  have e3 : (Nat.size D + Nat.size (g + 1) + 3) ^ 53 ≤ (Nat.size D + Nat.size (g + 1) + 3) ^ 107 :=
    Nat.pow_le_pow_right hX (by norm_num)
  exact_mod_cast (show 2 * (KR k b₀ * (Nat.size D + Nat.size (g + 1) + 3) ^ 53) ≤
    143 * KR k b₀ * (Nat.size D + Nat.size (g + 1) + 3) ^ 107 by omega)

theorem geomLoop_cost {e : ℕ} (he : 107 ≤ e) :
    (Rand.iter (geomE N D 1) (loopBodyD k b₀ (.var 10) (geomRound.den k b₀))).cost 0 ≤
      2 * ((KGeom k b₀ c₁ : ℝ≥0∞) + KGeom k b₀ c₁ + KGeom k b₀ c₁) * ((geometric q).cost e + 1) := by
  refine RS.loop_cost_le_x (e := e) k b₀ (.var 10) geomRound (geomBody q) (geomE N D) (geomOut N D)
    (fun σ => σ 9) (fun g => by simp [geomE]) (fun σ => σ 9) (fun g => by simp [geomOut])
    (fun g => by simp [LE.eval, geomE]) (fun g => by simp [LE.eval, geomOut]) (KGeom k b₀ c₁) (KGeom k b₀ c₁)
    (fun g => geomStep_impl k b₀ N D q hD hND hq c₁ hc₁ g he) (fun g => ?_) (KGeom k b₀ c₁) (fun g g' hg' => ?_)
    (fun g => ?_) 1
  · have h1 := opc_geom_le k b₀ N D hD hND g (geomE N D g) (geomE_le N D hD hND g) (.var 10)
      (by simp [LE.mb])
    calc (2 : ℝ≥0∞) * (opc k (bitsE b₀ (.var 10 : LE 11) (geomE N D g)) : ℝ≥0∞)
        ≤ ((2 * (KR k b₀ * (Nat.size D + Nat.size (g + 1) + 3) ^ 53) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast Nat.mul_le_mul_left 2 h1
      _ ≤ KGeom k b₀ c₁ * (geomBody q g).cost e := small_geom k b₀ N D q hD hND hq c₁ hc₁ g he
      _ ≤ KGeom k b₀ c₁ * ((geomBody q g).cost e + 1) := by gcongr; exact le_self_add
  · -- the exiting round produced `g' = g`
    have hgg : g' = g := by
      rw [geomBody, dist_bind, tsum_unit, dist_work, one_mul, dist_bind] at hg'
      obtain ⟨b, hb⟩ : ∃ b, (bernoulli q).dist b *
          (Rand.pure (if b then Sum.inr g else Sum.inl (g + 1)) : Rand (ℕ ⊕ ℕ)).dist (.inr g') ≠ 0 :=
        not_forall.mp (fun hn => hg' (ENNReal.tsum_eq_zero.mpr hn))
      cases b with
      | false => simp [dist_pure] at hb
      | true =>
        have : (Sum.inr g : ℕ ⊕ ℕ) = .inr g' := by
          by_contra hc; simp only [if_true] at hb; rw [dist_pure_ne hc, mul_zero] at hb; exact hb rfl
        cases this; rfl
    subst hgg
    have h1 := opc_geom_le k b₀ N D hD hND g' (geomOut N D g')
      (fun j => by fin_cases j <;> simp [geomOut, hND] <;> omega) (.var 10)
      (by simp [LE.mb])
    calc (2 : ℝ≥0∞) * (opc k (bitsE b₀ (.var 10 : LE 11) (geomOut N D g')) : ℝ≥0∞)
        ≤ ((2 * (KR k b₀ * (Nat.size D + Nat.size (g' + 1) + 3) ^ 53) : ℕ) : ℝ≥0∞) := by
          exact_mod_cast Nat.mul_le_mul_left 2 h1
      _ ≤ KGeom k b₀ c₁ * (geomBody q g').cost e := small_geom k b₀ N D q hD hND hq c₁ hc₁ g' he
      _ ≤ KGeom k b₀ c₁ * ((geomBody q g').cost e + 1) := by gcongr; exact le_self_add
  · rw [geomBody_cost]
    refine le_trans ?_ le_self_add
    exact_mod_cast Nat.one_le_pow _ _ (by omega)

end Cost2

/-- An iteration costs at least its first round. -/
theorem cost_iter_ge {S α : Type} (e : ℕ) (s : S) (f : S → Rand (S ⊕ α)) :
    (f s).cost e ≤ (Rand.iter s f).cost e := by
  rw [cost_iter]
  have := iterCostLim_fix (fun s x => (f s).dist x) (fun s => (f s).cost e) s
  unfold iterCostLim at this
  rw [this]
  unfold costOp
  exact le_self_add

section Main

variable (k b₀ N D : ℕ) (q : ℚ) (hD : 0 < D) (hND : N ≤ D) (hq : ((N : ℚ) / D) = q) (c₁ : ℕ)
  (hc₁ : Nat.size D + 1 ≤ c₁ * (bitSize q + 1))
include hD hND hq hc₁

/-- **`geomRS` implements `Rand.geometric q`**, when `N / D = q` and `D` has at most `c₁ (bitSize q + 1)` bits. -/
theorem geomRS_geometric {e : ℕ} (he : 107 ≤ e) :
    Impl (geomRS.den k b₀ (geomIn N D)) (geometric q) (fun g => geomOut N D g) (7 * KGeom k b₀ c₁) e := by
  have hlaw : Impl (geomRS.den k b₀ (geomIn N D)) (geometric q) (fun g => geomOut N D g) ⊤ e := by
    refine Impl.top_of_law fun G => ?_
    rw [geomRS, RS.den, tsum_bind, RS.den, tsum_work, tsum_rpure, exec_geomInit, RS.den, tsum_work,
      (geomLoop_law k b₀ N D q hD hND hq c₁ hc₁ (e := e)).1]
  refine Impl.of_top hlaw ?_
  set X := Nat.size D + Nat.size (1 + 1) + 3 with hX
  have hX1 : 1 ≤ X := by omega
  -- the initialization and the first test
  have hinit : ((RS.det (LS.seq (.assign 9 (.const 1)) (.assign 10 (.const 1)) : LS 11)).den k b₀
      (geomIn N D)).cost 0 ≤ ((6 * (KR k b₀ * X ^ 53) : ℕ) : ℝ≥0∞) := by
    rw [RS.cost_det]
    have hsz : ∀ j, Nat.size (geomIn N D j) ≤ Nat.size D + Nat.size (1 + 1) := fun j =>
      (size_le_msz _ j).trans (msz_pow_le (D := D) (s := 1) _ (fun j => by fin_cases j <;> simp [geomIn, hND]))
    have h1 := bitsS_le_of_straight (b₀ := b₀) (LS.seq (.assign 9 (.const 1)) (.assign 10 (.const 1)) : LS 11)
      (by simp [LS.Straight]) _ hsz
    have h2 : (LS.seq (.assign 9 (.const 1)) (.assign 10 (.const 1)) : LS 11).bm (Nat.size D + Nat.size (1 + 1)) ≤
        Nat.size D + Nat.size (1 + 1) + 1 := by
      simp only [LS.bm, LE.bm, Nat.size_one]; omega
    have h3 : (LS.seq (.assign 9 (.const 1)) (.assign 10 (.const 1)) : LS 11).steps (geomIn N D) ≤ 6 := by
      simp [LS.steps, LE.steps]
    have h4 := opc_le_KR k b₀ (Nat.size D + Nat.size (1 + 1) + 2)
    have h5 : opc k (bitsS b₀ (LS.seq (.assign 9 (.const 1)) (.assign 10 (.const 1))) (geomIn N D)) ≤
        opc k (max b₀ (Nat.size D + Nat.size (1 + 1) + 2)) := opc_mono' (by omega)
    exact_mod_cast Nat.mul_le_mul h3 (h5.trans h4)
  have hcond : condC k b₀ (.var 10 : LE 11) (geomE N D 1) ≤ 3 * (KR k b₀ * X ^ 53) := by
    unfold condC
    simp only [LE.steps]
    exact Nat.mul_le_mul_left 3 (opc_geom_le k b₀ N D hD hND 1 (geomE N D 1) (geomE_le N D hD hND 1) (.var 10)
      (by simp [LE.mb]))
  have hsmall : ((9 * (KR k b₀ * X ^ 53) : ℕ) : ℝ≥0∞) ≤ KGeom k b₀ c₁ * (geometric q).cost e := by
    have h1 : 9 * (KR k b₀ * X ^ 53) ≤ 143 * KR k b₀ * X ^ 107 := by
      have e3 : X ^ 53 ≤ X ^ 107 := Nat.pow_le_pow_right hX1 (by norm_num)
      clear_value X
      generalize X ^ 53 = P at *
      generalize X ^ 107 = P' at *
      have := Nat.mul_le_mul_left (KR k b₀) e3
      nlinarith
    refine ((Nat.cast_le.2 h1).trans (geom_absorb k b₀ D q c₁ hc₁ 1 he)).trans ?_
    gcongr
    exact cost_iter_ge e 1 (geomBody q)
  have hloop := geomLoop_cost k b₀ N D q hD hND hq c₁ hc₁ he
  clear_value X
  generalize KR k b₀ * X ^ 53 = A at hinit hcond hsmall
  generalize (geometric q).cost e = T at hsmall hloop
  rw [geomRS]
  refine (RS.cost_seq_le k b₀ _ _ _ (C := ((3 * A : ℕ) : ℝ≥0∞) +
      2 * ((KGeom k b₀ c₁ : ℝ≥0∞) + KGeom k b₀ c₁ + KGeom k b₀ c₁) * (T + 1)) fun σ1 hσ1 => ?_).trans ?_
  · rw [RS.dist_det _ _ _ _ _ hσ1, exec_geomInit, RS.den, Rand.cost_bind_work]
    simp only [pow_zero, mul_one]
    exact add_le_add (by exact_mod_cast hcond) hloop
  · have h5 : ((6 * A : ℕ) : ℝ≥0∞) + (((3 * A : ℕ) : ℝ≥0∞) +
        2 * ((KGeom k b₀ c₁ : ℝ≥0∞) + KGeom k b₀ c₁ + KGeom k b₀ c₁) * (T + 1)) =
        ((9 * A : ℕ) : ℝ≥0∞) + 6 * KGeom k b₀ c₁ * (T + 1) := by
      push_cast; ring
    calc _ ≤ ((6 * A : ℕ) : ℝ≥0∞) + (((3 * A : ℕ) : ℝ≥0∞) +
          2 * ((KGeom k b₀ c₁ : ℝ≥0∞) + KGeom k b₀ c₁ + KGeom k b₀ c₁) * (T + 1)) := add_le_add hinit le_rfl
      _ = ((9 * A : ℕ) : ℝ≥0∞) + 6 * KGeom k b₀ c₁ * (T + 1) := h5
      _ ≤ KGeom k b₀ c₁ * T + 6 * KGeom k b₀ c₁ * (T + 1) := by gcongr
      _ ≤ 7 * KGeom k b₀ c₁ * (T + 1) := by
          have : (KGeom k b₀ c₁ : ℝ≥0∞) * T ≤ KGeom k b₀ c₁ * (T + 1) := by gcongr; exact le_self_add
          calc (KGeom k b₀ c₁ : ℝ≥0∞) * T + 6 * KGeom k b₀ c₁ * (T + 1)
              ≤ KGeom k b₀ c₁ * (T + 1) + 6 * KGeom k b₀ c₁ * (T + 1) := add_le_add this le_rfl
            _ = 7 * KGeom k b₀ c₁ * (T + 1) := by ring

end Main

end Comp

end

end RM

end RegularSampling
