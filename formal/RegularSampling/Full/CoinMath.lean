/-
  The coin biases' programs: the computed numerators approximate `2^j x`.

  Positivity facts (`qp_pos'`, `kNkD_pos`, `Γ`), the BASE child's flag and count (`vld_count`: `N_c · flag` is the
  number of completions), and the per-type bias estimates.
-/
import RegularSampling.Full.CoinGlue
import RegularSampling.Full.KGlue
import RegularSampling.Full.FBGlue
import RegularSampling.Full.BaseGlue

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp Num Finset BaseNode BaseCount

noncomputable section

variable (Θ : FullParams)

/-! ### Positivity -/

theorem qp_pos' {n d : ℕ} {v : RegNode n} {u : Fin n} {S : Finset (Fin n)} (hS : S ∈ v.nbhds d u) :
    0 < qp d v u S := by
  have hw : ∀ j, 0 < weight d v j := fun j => Real.exp_pos _
  have hE : 0 ≤ ((((v.cands d u).sort (· ≤ ·)).map (weight d v) : Multiset ℝ)).esymm (v.resDeg d u) :=
    Rand.esymm_nonneg _ (fun y hy => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy; exact (hw j).le) _
  have hc0 : (0 : ℝ) < (v.nbhds d u).card := by exact_mod_cast (Finset.card_pos.2 ⟨S, hS⟩)
  simp only [qp, hS, ↓reduceIte]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (by norm_num) (div_nonneg (Finset.prod_nonneg fun j _ => (hw j).le) hE)) (by positivity)

theorem Γ_pos (hΘ : Θ.Supported) : 0 < Θ.Γ := by have := hΘ.2.2.2.2.1; linarith

theorem Γn_pos (hΘ : Θ.Supported) : 0 < qn Θ.Γ := qn_pos _ (Θ.Γ_pos hΘ)

theorem Γ_eq (hΘ : Θ.Supported) : ((qn Θ.Γ : ℝ) / (qd Θ.Γ : ℝ)) = (Θ.Γ : ℝ) := by
  have := q_eq Θ.Γ (Θ.Γ_pos hΘ).le
  have e : ((Θ.Γ : ℚ) : ℝ) = (((qn Θ.Γ : ℚ) / (qd Θ.Γ : ℚ) : ℚ) : ℝ) := by rw [← this]
  rw [e]; push_cast; rfl

/-- **The `K_m` factors are positive.** -/
theorem kNkD_pos (hΘ : Θ.Supported) (m : ℕ) :
    0 < HL.kN (qn Θ.cp) (qd Θ.cp) Θ.m₁ m ∧ 0 < HL.kD (qn Θ.cp) (qd Θ.cp) Θ.m₁ m := by
  obtain ⟨-, -, -, -, -, hcp, hcube, -, -⟩ := hΘ
  set a := qn Θ.cp
  set b := qd Θ.cp
  have hb : 0 < b := qd_pos _
  have ha : 0 < a := qn_pos _ (by linarith)
  have hcpab : (a : ℚ) / b = Θ.cp := Θ.cp_eq (by linarith)
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  have hab : (a : ℚ) = Θ.cp * b := by rw [← hcpab]; field_simp
  have hm1 : 1 ≤ Θ.m₁ := by
    by_contra h0
    have : Θ.m₁ = 0 := by omega
    rw [this] at hcube; norm_num at hcube; linarith
  have hfac : ∀ i : ℕ, 0 < HL.kfN a b (Θ.m₁ + 1 + i) ∧ 0 < HL.kfD a b (Θ.m₁ + 1 + i) := by
    intro i
    set k := Θ.m₁ + 1 + i with hk
    have hk1 : (1 : ℤ) ≤ (k : ℤ) - 1 := by rw [hk]; push_cast; omega
    have hkq : ((Θ.m₁ : ℚ)) ≤ (k : ℚ) - 1 := by rw [hk]; push_cast; linarith [(Nat.cast_nonneg i : (0 : ℚ) ≤ i)]
    have hcubeq : (Θ.m₁ : ℚ) ^ 3 ≤ ((k : ℚ) - 1) ^ 3 := pow_le_pow_left₀ (by positivity) hkq 3
    have hD : (a : ℚ) < b * ((k : ℚ) - 1) * ((k : ℚ) - 1) * ((k : ℚ) - 1) := by
      have h1 : (b : ℚ) * (2 * Θ.cp) ≤ b * ((k : ℚ) - 1) ^ 3 := by
        apply mul_le_mul_of_nonneg_left (hcube.trans hcubeq) hbq.le
      have hcp0 : (0 : ℚ) < Θ.cp := by linarith
      nlinarith
    have hDz : (a : ℤ) < b * ((k : ℤ) - 1) * ((k : ℤ) - 1) * ((k : ℤ) - 1) := by exact_mod_cast hD
    have hbz : (0 : ℤ) < b := by exact_mod_cast hb
    have hkz : (0 : ℤ) < k := by omega
    constructor
    · unfold HL.kfN; positivity
    · unfold HL.kfD
      have : (0 : ℤ) < b * ((k : ℤ) - 1) * ((k : ℤ) - 1) * ((k : ℤ) - 1) - a := by linarith
      positivity
  exact ⟨Finset.prod_pos fun i _ => (hfac i).1, Finset.prod_pos fun i _ => (hfac i).2⟩


/-! ### The BASE child's flag and count -/

section Base

variable {n d : ℕ} {c : RegNode n}

/-- The table's entry is the count whenever every degree is below `m`. -/
theorem count_enc' (hv : c.Consistent d) (hz : ∀ a, ypos c d a < c.m) (hdn : d ≤ n) :
    lkV n d (encE c.E) (encA c.A) = (c.completions d).card := by
  unfold lkV
  rw [setM_enc, setY_enc, code_enc hdn, tab_tval rfl _ (code_lt_four _ hz) (by rw [dlen_code _ hz]),
    tval_code _ hz le_rfl, card_completions hv]

/-- **The BASE child's count times its flag is the number of completions.** -/
theorem vld_count (hv : c.Consistent d) (hdn : d ≤ n) :
    (lkV n d (encE c.E) (encA c.A) : ℤ) * HL.vldV n d (encE c.E) (encA c.A) = (c.completions d).card := by
  have hm : (resL (encE c.E) n).length = c.m := mOf_enc c
  have hy : ∀ q (hq : q < c.m), rdY n d (encE c.E) (encA c.A) (HL.resR (encE c.E) n q) = ypos c d ⟨q, hq⟩ :=
    fun q hq => yS_enc c ⟨q, hq⟩
  by_cases hz : ∀ a, ypos c d a < c.m
  · have h1 : HL.vldV n d (encE c.E) (encA c.A) = 1 := by
      unfold HL.vldV
      refine Finset.prod_eq_one fun q hq => ?_
      rw [hm] at hq ⊢
      have hq' := mem_range.1 hq
      rw [hy q hq', if_pos (by exact_mod_cast hz ⟨q, hq'⟩)]
    rw [h1, mul_one, count_enc' hv hz hdn]
  · push_neg at hz
    obtain ⟨a, ha⟩ := hz
    have h0 : HL.vldV n d (encE c.E) (encA c.A) = 0 := by
      unfold HL.vldV
      refine Finset.prod_eq_zero (i := a.val) (by rw [hm]; exact mem_range.2 a.2) ?_
      rw [hy a.val a.2, hm, if_neg (by push_cast; exact_mod_cast not_lt.2 ha)]
    have hc : (c.completions d).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro G hG
      have := ypos_lt hv ⟨G, hG⟩ a
      omega
    rw [h0, hc]; simp

end Base

end

end FullParams

end RegularSampling
