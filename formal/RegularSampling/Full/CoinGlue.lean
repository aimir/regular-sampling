/-
  The coin biases' programs: the HL program's initial state.

  After the LOOP prefix (`pSt`), the HL wrapper's initial state (`initSt inpH`) holds the coin's values in the input
  registers `96–107` and zeros elsewhere (`coin_initG`, `coin_initF`), and it is `Good` at any offset above the
  values' sizes.
-/
import RegularSampling.Full.CoinNodeHT

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp Num

noncomputable section

section Glue

variable (X w : ℕ) (hw : 310 + w ≤ X)

/-! ### The prefix's state -/

theorem ne_of_val' {k : ℕ} {r s : Fin k} (h : r.val ≠ s.val) : r ≠ s := fun e => h (congrArg Fin.val e)

theorem preSt_tv (τ0 : Fin (7 + abC X) → ℕ) (tv tc E' A' Nc : ℕ) : preSt X w hw τ0 tv tc E' A' Nc (tvR X w hw) = tv := by
  have t1 := tvR_val X w hw; have t2 := EcR_val X w hw; have t3 := AcR_val X w hw; have t4 := tcR_val X w hw
  have t5 := NcR_val X w hw
  unfold preSt
  rw [Function.update_of_ne (ne_of_val' (by omega)), Function.update_of_ne (ne_of_val' (by omega)),
    Function.update_of_ne (ne_of_val' (by omega)), Function.update_of_ne (ne_of_val' (by omega)), Function.update_self]

theorem preSt_tc (τ0 : Fin (7 + abC X) → ℕ) (tv tc E' A' Nc : ℕ) : preSt X w hw τ0 tv tc E' A' Nc (tcR X w hw) = tc := by
  have t1 := tvR_val X w hw; have t2 := EcR_val X w hw; have t3 := AcR_val X w hw; have t4 := tcR_val X w hw
  have t5 := NcR_val X w hw
  unfold preSt
  rw [Function.update_of_ne (ne_of_val' (by omega)), Function.update_of_ne (ne_of_val' (by omega)),
    Function.update_of_ne (ne_of_val' (by omega)), Function.update_self]

theorem preSt_E (τ0 : Fin (7 + abC X) → ℕ) (tv tc E' A' Nc : ℕ) : preSt X w hw τ0 tv tc E' A' Nc (EcR X w hw) = E' := by
  have t1 := tvR_val X w hw; have t2 := EcR_val X w hw; have t3 := AcR_val X w hw; have t4 := tcR_val X w hw
  have t5 := NcR_val X w hw
  unfold preSt
  rw [Function.update_of_ne (ne_of_val' (by omega)), Function.update_of_ne (ne_of_val' (by omega)),
    Function.update_self]

theorem preSt_A (τ0 : Fin (7 + abC X) → ℕ) (tv tc E' A' Nc : ℕ) : preSt X w hw τ0 tv tc E' A' Nc (AcR X w hw) = A' := by
  have t3 := AcR_val X w hw; have t5 := NcR_val X w hw
  unfold preSt
  rw [Function.update_of_ne (ne_of_val' (by omega)), Function.update_self]

theorem preSt_N (τ0 : Fin (7 + abC X) → ℕ) (tv tc E' A' Nc : ℕ) : preSt X w hw τ0 tv tc E' A' Nc (NcR X w hw) = Nc := by
  unfold preSt; rw [Function.update_self]

/-! ### The HL program's initial state -/

/-- **The initial state holds the values** in the input registers and zeros in `120–123`. -/
theorem initSt_vals (τ : Fin (7 + abC X) → ℕ) (V : HL.CVals)
    (h0 : τ (pRC X 0) = V.n) (h1 : τ (pRC X 1) = V.d) (h2 : τ (pRC X 2) = V.E) (h3 : τ (pRC X 3) = V.A)
    (h4 : τ (pRC X 4) = V.u) (h7 : τ (pRC X 7) = V.S) (hj : τ (vA (abC X) 0) = V.j) (ht : τ (tvR X w hw) = V.tv)
    (hE : τ (EcR X w hw) = V.E') (hA : τ (AcR X w hw) = V.A') (hc : τ (tcR X w hw) = V.tc)
    (hN : τ (NcR X w hw) = V.Nc) :
    V.F HL.rIn (HL.initSt (b := 24) (inpH X w hw) τ) ∧ HL.CVals.Z HL.rZ (HL.initSt (b := 24) (inpH X w hw) τ) := by
  constructor
  · intro r hr
    simp only [HL.rIn, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [HL.initSt, HL.srcV, inpH, HL.CVals.val, h0, h1, h2, h3, h4, h7, hj, ht, hE, hA, hc, hN]
  · intro r hr
    simp only [HL.rZ, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [HL.initSt, HL.srcV, inpH]

/-- **The initial state is `Good`** when the read registers are below `O`. -/
theorem initSt_good {a n : ℕ} (inp : Fin a → Option (Fin n)) (τ : Fin n → ℕ) {O L : ℕ} (hO : 1 ≤ O)
    (h : ∀ x r, inp x = some r → τ r < O) : HL.Good O L (HL.initSt (b := 24) inp τ) := by
  refine ⟨fun x => ?_, fun _ _ => by simp [HL.initSt]; omega, fun _ _ _ => rfl⟩
  simp only [HL.initSt, HL.srcV]
  split
  · simp; omega
  · rename_i r hr
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast h x r hr

end Glue


/-! ### At a coin -/

section Coin

variable (X w : ℕ) (hw : 310 + w ≤ X) (Θ : FullParams) (c₀ c₁ p₀ : ℕ)

theorem pSt_pRC {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) (τ0 : Fin (7 + abC X) → ℕ)
    (i : Fin 64) : pSt X w hw Θ d v u S τ0 (pRC X i) = τ0 (pRC X i) :=
  preSt_of_val X w hw τ0 _ _ _ _ _ (Or.inl (by rw [pRC_val]; omega))

theorem pSt_vA0 {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) (τ0 : Fin (7 + abC X) → ℕ) :
    pSt X w hw Θ d v u S τ0 (vA (abC X) 0) = τ0 (vA (abC X) 0) :=
  preSt_of_val X w hw τ0 _ _ _ _ _ (Or.inl (by simp [vA]))

theorem lkV_lt (n d E A : ℕ) : lkV n d E A < 2 ^ (n * n + 1) := by
  unfold lkV
  refine (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
  have := setM_le E n
  have := Nat.mul_le_mul this this
  omega

/-- **The HL program's initial state at a coin**: the values, and `Good` above their sizes. -/
theorem coin_init {n d : ℕ} (v : RegNode n) (u : Fin n) (S : Finset (Fin n)) (z : Fin (2 + X) → ℕ) (j u' : ℕ)
    (cc : Fin 4 → ℤ) (res : ℤ) {κ L : ℕ} (hκn : n * n + 3 ≤ κ) (hj : j < 2 ^ κ) (hdn : d ≤ n) :
    (cv0 Θ c₀ c₁ p₀ d v u S j cc res).F HL.rIn (HL.initSt (b := 24) (inpH X w hw)
        (pSt X w hw Θ d v u S (apE (cdat X n d (encE v.E) (encA v.A) u (encE S) z) (j, u')))) ∧
      HL.CVals.Z HL.rZ (HL.initSt (b := 24) (inpH X w hw)
        (pSt X w hw Θ d v u S (apE (cdat X n d (encE v.E) (encA v.A) u (encE S) z) (j, u')))) ∧
      HL.Good (2 ^ κ) L (HL.initSt (b := 24) (inpH X w hw)
        (pSt X w hw Θ d v u S (apE (cdat X n d (encE v.E) (encA v.A) u (encE S) z) (j, u')))) := by
  set σ := cdat X n d (encE v.E) (encA v.A) u (encE S) z with hσ
  set τ := pSt X w hw Θ d v u S (apE σ (j, u')) with hτ
  have vp : ∀ i : Fin 64, τ (pRC X i) = Function.update (propB n d (encE v.E) (encA v.A) u 0) 7 (encE S) i :=
    fun i => by
      rw [hτ, pSt_pRC]
      show Fin.append _ σ (Fin.natAdd 7 (Fin.castAdd (2 + X) i)) = _
      rw [Fin.append_right, hσ, cdat, Fin.append_left]
  have vj : τ (vA (abC X) 0) = j := by rw [hτ, pSt_vA0]; rfl
  have v0 : τ (pRC X 0) = n := by rw [vp]; rfl
  have v1 : τ (pRC X 1) = d := by rw [vp]; rfl
  have v2 : τ (pRC X 2) = encE v.E := by rw [vp]; rfl
  have v3 : τ (pRC X 3) = encA v.A := by rw [vp]; rfl
  have v4 : τ (pRC X 4) = u := by rw [vp]; rfl
  have v7 : τ (pRC X 7) = encE S := by rw [vp]; rfl
  have vt : τ (tvR X w hw) = tyCode (Θ.nodeType d v) := preSt_tv X w hw _ _ _ _ _ _
  have vE : τ (EcR X w hw) = encE (v.expose u S).E := preSt_E X w hw _ _ _ _ _ _
  have vA' : τ (AcR X w hw) = encA (v.expose u S).A := preSt_A X w hw _ _ _ _ _ _
  have vc : τ (tcR X w hw) = tyCode (Θ.nodeType d (v.expose u S)) := preSt_tc X w hw _ _ _ _ _ _
  have vN : τ (NcR X w hw) = ncV n d (v.expose u S) (tyCode (Θ.nodeType d (v.expose u S))) :=
    preSt_N X w hw _ _ _ _ _ _
  obtain ⟨hF, hZ⟩ := initSt_vals X w hw τ (cv0 Θ c₀ c₁ p₀ d v u S j cc res) v0 v1 v2 v3 v4 v7 vj vt vE vA' vc vN
  refine ⟨hF, hZ, initSt_good _ _ Nat.one_le_two_pow fun x r h => ?_⟩
  -- the bounds
  have hκ2 : κ < 2 ^ κ := Nat.lt_two_pow_self
  have hnκ : n < κ := by have := Nat.le_mul_self n; omega
  have hpn : 2 ^ n ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) hnκ.le
  have hnn : 2 ^ (n * n + 1) ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn2 : n < 2 ^ n := Nat.lt_two_pow_self
  have hA2 : 2 ^ (n * n) ≤ 2 ^ (n * n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht5 : ∀ t : NodeType, tyCode t < 2 ^ κ := fun t =>
    lt_of_le_of_lt (by cases t <;> simp [tyCode]) (show 5 < 2 ^ κ from lt_of_lt_of_le (by norm_num)
      (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 3 ≤ κ by omega)))
  have hNc : ncV n d (v.expose u S) (tyCode (Θ.nodeType d (v.expose u S))) < 2 ^ κ := by
    unfold ncV; split_ifs
    · exact (lkV_lt _ _ _ _).trans_le hnn
    · positivity
  unfold inpH at h
  repeat' (split at h)
  all_goals first
    | (cases h; first
        | (rw [v0]; omega) | (rw [v1]; omega) | (rw [v2]; have := encE_lt v.E; omega)
        | (rw [v3]; have := encA_lt v.A; omega) | (rw [v4]; have := u.2; omega) | (rw [v7]; have := encE_lt S; omega)
        | (rw [vj]; exact hj) | (rw [vt]; exact ht5 _) | (rw [vE]; have := encE_lt (v.expose u S).E; omega)
        | (rw [vA']; have := encA_lt (v.expose u S).A; omega) | (rw [vc]; exact ht5 _) | (rw [vN]; exact hNc))
    | simp at h

end Coin

end

end FullParams

end RegularSampling
