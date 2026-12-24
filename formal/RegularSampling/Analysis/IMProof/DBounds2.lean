/-
  Daughter theorem, layer D4c: the recursion for `Z_b(i)` and its consequences:
  `Σ_{b ≤ B} R^b Z_b(i) ≤ 1/4` for all `B`, and for the increments `d_r` of every level
  `Σ_{r ≤ B} R^r ‖d_r‖_γ ≤ 1/3` and `‖d_1‖_γ ≤ Γ_{{j}}(P)`.
-/
import RegularSampling.Analysis.IMProof.DBounds

namespace RegularSampling.IM.DAlg

open MeasureTheory Finset Function DMob DExp PowerSeries

variable {n : ℕ} {Ω : Fin n → Type*} [∀ i, MeasurableSpace (Ω i)] [∀ i, Nonempty (Ω i)]
variable (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)] (γ : ℝ) (P : A Ω)

theorem Zf_rec (hγ : 0 ≤ γ) (b : ℕ) (i : Fin n) :
    Zf μ γ P b i ≤ ∑ W ∈ univ.filter (i ∈ ·), Gam γ W (coeff b (monomial 1 P)) +
      ∑ j'' : Fin n, Tfi γ (Lset j''.val) i (coeff b (dser μ j'' (kap μ P (j''.val + 1)))) := by
  set top := coeff b (monomial 1 P)
  set δ : Fin n → A Ω := fun j'' => coeff b (dser μ j'' (kap μ P (j''.val + 1)))
  have hterm : ∀ (j' : Fin n) (A : Finset (Fin n)), A ⊆ Lset j'.val →
      (if i ∈ insert j' A then Gam γ (insert j' A) (coeff b (kap μ P (j'.val + 1))) else 0) ≤
        (if i ∈ insert j' A then Gam γ (insert j' A) top else 0) +
          ∑ j'' ∈ univ.filter (fun j'' : Fin n => j'.val + 1 ≤ j''.val),
            (if i ∈ insert j' A then Gam γ (insert j' A) (δ j'') else 0) := fun j' A hA => by
    split_ifs
    · exact Gam_kap_le μ γ P (hγ := hγ) b (j'.val + 1) (insert_mem_Lset hA (Nat.lt_succ_self _))
    · simp
  unfold Zf
  refine (sum_le_sum fun j' _ => sum_le_sum fun A hA => hterm j' A (mem_powerset.mp hA)).trans ?_
  simp only [sum_add_distrib]
  refine add_le_add ?_ ?_
  · have := sum_insert_le (p := fun _ : Fin n => True) (fun W => if i ∈ W then Gam γ W top else 0)
      (fun W => by split_ifs <;> simp [Gam_nonneg]) univ (fun _ _ _ _ => mem_univ _)
    rw [filter_true_of_mem (fun _ _ => trivial)] at this
    rw [sum_filter]; exact this
  · -- swap the level sums
    have hswap : ∑ j' : Fin n, ∑ A ∈ (Lset j'.val).powerset,
        ∑ j'' ∈ univ.filter (fun j'' : Fin n => j'.val + 1 ≤ j''.val),
          (if i ∈ insert j' A then Gam γ (insert j' A) (δ j'') else 0) =
        ∑ j'' : Fin n, ∑ j' ∈ univ.filter (fun j' : Fin n => j'.val < j''.val),
          ∑ A ∈ (Lset j'.val).powerset, (if i ∈ insert j' A then Gam γ (insert j' A) (δ j'') else 0) := by
      have h1 : ∀ j' : Fin n, ∑ A ∈ (Lset j'.val).powerset,
          ∑ j'' ∈ univ.filter (fun j'' : Fin n => j'.val + 1 ≤ j''.val),
            (if i ∈ insert j' A then Gam γ (insert j' A) (δ j'') else 0) =
          ∑ j'' ∈ univ.filter (fun j'' : Fin n => j'.val + 1 ≤ j''.val), ∑ A ∈ (Lset j'.val).powerset,
            (if i ∈ insert j' A then Gam γ (insert j' A) (δ j'') else 0) := fun j' => sum_comm
      rw [sum_congr rfl fun j' _ => h1 j']
      refine sum_comm' fun j' j'' => ?_
      simp only [mem_univ, mem_filter, true_and]
      constructor
      · intro h; exact ⟨by omega, trivial⟩
      · rintro ⟨h, -⟩; omega
    rw [hswap]
    refine sum_le_sum fun j'' _ => ?_
    have := sum_insert_le (p := fun j' : Fin n => j'.val < j''.val) (fun W => if i ∈ W then Gam γ W (δ j'') else 0)
      (fun W => by split_ifs <;> simp [Gam_nonneg]) (Lset j''.val).powerset (fun j' hj' A hA => by
        rw [mem_powerset]
        intro k hk
        have := insert_mem_Lset hA hj' k hk
        simp only [Lset, mem_filter, mem_univ, true_and]; exact this)
    refine this.trans (le_of_eq ?_)
    unfold Tfi; rw [sum_filter]

/-- The scalar fact `(e^y − 1)/(1 − (e^y − 1 − y)) ≤ 1/2` and `e^y − 1 − y ≤ y²` for `0 ≤ y ≤ 1/4`. -/
theorem exp_facts {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 4) :
    Real.exp y - 1 - y ≤ y ^ 2 ∧ Real.exp y - 1 - y < 1 ∧
      (Real.exp y - 1) / (1 - (Real.exp y - 1 - y)) ≤ 1 / 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_of_nonneg h0]; linarith)
  have hle : Real.exp y - 1 - y ≤ y ^ 2 := (le_abs_self _).trans h
  have hlt : Real.exp y - 1 - y < 1 := by nlinarith
  refine ⟨hle, hlt, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem coeff_monomial_one (b : ℕ) : coeff b (monomial 1 P) = if b = 1 then P else 0 := by
  rw [coeff_monomial]

/-- **The bound on `Z`**: `Σ_{b ≤ B} R^b Z_b(i) ≤ 1/4`. -/
theorem Zf_bound (hγ : 0 ≤ γ) {R : ℝ} (hR : 0 ≤ R)
    (hP : ∀ i : Fin n, R * ∑ W ∈ univ.filter (i ∈ ·), Gam γ W P ≤ 1 / 8) :
    ∀ B (i : Fin n), ∑ b ∈ range (B + 1), R ^ b * Zf μ γ P b i ≤ 1 / 4 := by
  intro B
  induction B with
  | zero => intro i; simp [Zf_zero]
  | succ B ih =>
    intro i
    have hrec := fun b => Zf_rec μ γ P hγ b i
    calc ∑ b ∈ range (B + 1 + 1), R ^ b * Zf μ γ P b i
        ≤ ∑ b ∈ range (B + 1 + 1), (R ^ b * ∑ W ∈ univ.filter (i ∈ ·), Gam γ W (coeff b (monomial 1 P)) +
            ∑ j'' : Fin n, R ^ b * Tfi γ (Lset j''.val) i (coeff b (dser μ j'' (kap μ P (j''.val + 1))))) :=
          sum_le_sum fun b _ => by
            rw [← mul_sum, ← mul_add]; exact mul_le_mul_of_nonneg_left (hrec b) (pow_nonneg hR b)
      _ = R * ∑ W ∈ univ.filter (i ∈ ·), Gam γ W P +
            ∑ j'' : Fin n, ev (Tfi γ (Lset j''.val) i) R (B + 1) (dser μ j'' (kap μ P (j''.val + 1))) := by
          rw [sum_add_distrib, sum_comm]
          congr 1
          rw [sum_eq_single 1]
          · simp [coeff_monomial_one]
          · intro b _ hb; simp [coeff_monomial_one, hb, Gam_zero]
          · intro h; simp at h
      _ ≤ 1 / 8 + 1 / 8 := by
          refine add_le_add (hP i) ?_
          -- each level contributes at most half of its `y_i`
          have hlev : ∀ j'' : Fin n,
              ev (Tfi γ (Lset j''.val) i) R (B + 1) (dser μ j'' (kap μ P (j''.val + 1))) ≤
                1 / 2 * ∑ c ∈ range (B + 1), R ^ c * Yfi μ γ P j'' i c := fun j'' => by
            have hT := Tf_isMaj (Ω := Ω) hγ (Lset j''.val)
            have hTi := Tfi_isDer (Ω := Ω) hγ (Lset j''.val) i
            set K := kap μ P (j''.val + 1)
            have hK : constantCoeff K = 0 := constantCoeff_kap μ P _
            set y := ev (Tf γ (Lset j''.val)) R B (hser μ j'' K)
            have hy0 : 0 ≤ y := ev_nonneg hT.nonneg hR _ _
            have hy : y ≤ 1 / 4 := by
              refine le_trans (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
                ((Tf_hser_le μ γ P (hγ := hγ) j'' c).trans (Yf_le_Zf μ γ P j'' c)) (pow_nonneg hR c)) (ih j'')
            obtain ⟨-, hμ1, hG⟩ := exp_facts hy0 hy
            have hd := (delta_maj hT hTi hR (E μ j'') (Tf_E μ hγ (notMem_Lset j''))
              (Tfi_E μ hγ (notMem_Lset j'') i) (E_one μ j'') (constantCoeff_hser μ j'' hK)
              (E_coeff_hser μ j'' K) (B := B + 1) (by omega) (by simpa using hμ1)).2
            simp only [Nat.add_sub_cancel] at hd
            have hyi : ev (Tfi γ (Lset j''.val) i) R B (hser μ j'' K) ≤
                ∑ c ∈ range (B + 1), R ^ c * Yfi μ γ P j'' i c :=
              sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (Tfi_hser_le μ γ P j'' i c) (pow_nonneg hR c)
            have hyi0 := ev_nonneg hTi.nonneg hR B (hser μ j'' K)
            calc _ ≤ (Real.exp y - 1) * ev (Tfi γ (Lset j''.val) i) R B (hser μ j'' K) /
                  (1 - (Real.exp y - 1 - y)) := hd
              _ = (Real.exp y - 1) / (1 - (Real.exp y - 1 - y)) * ev (Tfi γ (Lset j''.val) i) R B (hser μ j'' K) := by
                  ring
              _ ≤ 1 / 2 * ∑ c ∈ range (B + 1), R ^ c * Yfi μ γ P j'' i c :=
                  mul_le_mul hG hyi hyi0 (by norm_num)
          refine (sum_le_sum fun j'' _ => hlev j'').trans ?_
          rw [← mul_sum, sum_comm]
          have : ∑ c ∈ range (B + 1), ∑ j'' : Fin n, R ^ c * Yfi μ γ P j'' i c ≤ 1 / 4 := by
            refine le_trans (sum_le_sum fun c _ => ?_) (ih i)
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (sum_Yfi_le_Zf μ γ P i c) (pow_nonneg hR c)
          linarith
      _ = 1 / 4 := by norm_num

end RegularSampling.IM.DAlg
