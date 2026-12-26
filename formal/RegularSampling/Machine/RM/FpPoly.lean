/-
  Certified numerics on the machine: the `F_p` program's offset, fold bound and operation count are polynomial.

  Every size the program needs is at most `K (n + 1)^E (p + 1)^D` (`PolyI`), where the degree `D` in the precision
  `p` is uniform (chosen before the constants `c₀ c₁ p₀ C`; only `K` and `E` depend on them), so the offset exponent
  `κ`, the fold bound `Kf` and the array bound `La` are polynomial in `n` and `p`, with a degree in `p` that does not
  depend on the parameters. (The size exponent of the whole sampler is fixed before the parameters, `exists_machine`.)
-/
import RegularSampling.Machine.RM.FpOKB
import RegularSampling.Machine.RM.HLExDeg
import RegularSampling.Machine.RM.FpExpoB

namespace RegularSampling

namespace RM

namespace HL

open Num Finset IM

/-! ### Polynomial bounds over the inputs -/

section Poly

variable (c₀ c₁ p₀ ℓ₀ r₀ : ℕ) (C : ℝ)

/-- The inputs with the fixed constants. -/
def FixI (I : FpIn) : Prop := I.c₀ = c₀ ∧ I.c₁ = c₁ ∧ I.p₀ = p₀ ∧ I.ℓ₀ = ℓ₀ ∧ I.r₀ = r₀ ∧ I.Inp C

end Poly

/-- `f` is at most `K (n + 1)^E (p + 1)^D`, the degree `D` in the precision uniform: chosen before the constants
`c₀ c₁ p₀ C` (the factor `K` and the degree `E` in `n` depend on them). -/
def PolyI (ℓ₀ r₀ : ℕ) (f : FpIn → ℕ) : Prop :=
  ∃ D : ℕ, ∀ (c₀ c₁ p₀ : ℕ) (C : ℝ), ∃ K E : ℕ, ∀ I, FixI c₀ c₁ p₀ ℓ₀ r₀ C I →
    f I ≤ K * (I.n + 1) ^ E * (I.p + 1) ^ D

section Poly

variable {ℓ₀ r₀ : ℕ}

namespace PolyI

theorem const (k : ℕ) : PolyI ℓ₀ r₀ (fun _ => k) := ⟨0, fun _ _ _ _ => ⟨k, 0, fun I _ => by simp⟩⟩

/-- A value depending only on the constants. -/
theorem cst (g : ℕ → ℕ → ℕ → ℕ) : PolyI ℓ₀ r₀ (fun I => g I.c₀ I.c₁ I.p₀) :=
  ⟨0, fun c₀ c₁ p₀ _ => ⟨g c₀ c₁ p₀, 0, fun I hI => by obtain ⟨h0, h1, h2, -⟩ := hI; simp [h0, h1, h2]⟩⟩

theorem c0 : PolyI ℓ₀ r₀ (fun I => I.c₀) := cst fun a _ _ => a
theorem c1 : PolyI ℓ₀ r₀ (fun I => I.c₁) := cst fun _ a _ => a
theorem p0 : PolyI ℓ₀ r₀ (fun I => I.p₀) := cst fun _ _ a => a

theorem n : PolyI ℓ₀ r₀ (fun I => I.n) := ⟨0, fun _ _ _ _ => ⟨1, 1, fun I _ => by simp⟩⟩

theorem p : PolyI ℓ₀ r₀ (fun I => I.p) := ⟨1, fun _ _ _ _ => ⟨1, 0, fun I _ => by simp⟩⟩

theorem mono {f g : FpIn → ℕ} (hg : PolyI ℓ₀ r₀ g)
    (h : ∀ c₀ c₁ p₀ C I, FixI c₀ c₁ p₀ ℓ₀ r₀ C I → f I ≤ g I) : PolyI ℓ₀ r₀ f := by
  obtain ⟨D, hD⟩ := hg
  refine ⟨D, fun c₀ c₁ p₀ C => ?_⟩
  obtain ⟨K, E, hK⟩ := hD c₀ c₁ p₀ C
  exact ⟨K, E, fun I hI => (h c₀ c₁ p₀ C I hI).trans (hK I hI)⟩

theorem add {f g : FpIn → ℕ} (hf : PolyI ℓ₀ r₀ f) (hg : PolyI ℓ₀ r₀ g) :
    PolyI ℓ₀ r₀ (fun I => f I + g I) := by
  obtain ⟨D₁, h₁⟩ := hf
  obtain ⟨D₂, h₂⟩ := hg
  refine ⟨max D₁ D₂, fun c₀ c₁ p₀ C => ?_⟩
  obtain ⟨K₁, E₁, k₁⟩ := h₁ c₀ c₁ p₀ C
  obtain ⟨K₂, E₂, k₂⟩ := h₂ c₀ c₁ p₀ C
  refine ⟨K₁ + K₂, max E₁ E₂, fun I hI => ?_⟩
  have bn : 1 ≤ I.n + 1 := by omega
  have bp : 1 ≤ I.p + 1 := by omega
  have m1 := Nat.mul_le_mul (Nat.mul_le_mul_left K₁ (Nat.pow_le_pow_right bn (le_max_left E₁ E₂)))
    (Nat.pow_le_pow_right bp (le_max_left D₁ D₂))
  have m2 := Nat.mul_le_mul (Nat.mul_le_mul_left K₂ (Nat.pow_le_pow_right bn (le_max_right E₁ E₂)))
    (Nat.pow_le_pow_right bp (le_max_right D₁ D₂))
  calc f I + g I ≤ K₁ * (I.n + 1) ^ max E₁ E₂ * (I.p + 1) ^ max D₁ D₂ +
        K₂ * (I.n + 1) ^ max E₁ E₂ * (I.p + 1) ^ max D₁ D₂ := Nat.add_le_add ((k₁ I hI).trans m1) ((k₂ I hI).trans m2)
    _ = _ := by ring

theorem mul {f g : FpIn → ℕ} (hf : PolyI ℓ₀ r₀ f) (hg : PolyI ℓ₀ r₀ g) :
    PolyI ℓ₀ r₀ (fun I => f I * g I) := by
  obtain ⟨D₁, h₁⟩ := hf
  obtain ⟨D₂, h₂⟩ := hg
  refine ⟨D₁ + D₂, fun c₀ c₁ p₀ C => ?_⟩
  obtain ⟨K₁, E₁, k₁⟩ := h₁ c₀ c₁ p₀ C
  obtain ⟨K₂, E₂, k₂⟩ := h₂ c₀ c₁ p₀ C
  refine ⟨K₁ * K₂, E₁ + E₂, fun I hI => ?_⟩
  calc f I * g I ≤ (K₁ * (I.n + 1) ^ E₁ * (I.p + 1) ^ D₁) * (K₂ * (I.n + 1) ^ E₂ * (I.p + 1) ^ D₂) :=
        Nat.mul_le_mul (k₁ I hI) (k₂ I hI)
    _ = K₁ * K₂ * (I.n + 1) ^ (E₁ + E₂) * (I.p + 1) ^ (D₁ + D₂) := by rw [pow_add, pow_add]; ring

theorem pow {f : FpIn → ℕ} (hf : PolyI ℓ₀ r₀ f) (k : ℕ) :
    PolyI ℓ₀ r₀ (fun I => f I ^ k) := by
  induction k with
  | zero => exact (const 1).mono fun _ _ _ _ I _ => by simp
  | succ k ih => exact (ih.mul hf).mono fun _ _ _ _ I _ => by rw [pow_succ]

theorem size {f : FpIn → ℕ} (hf : PolyI ℓ₀ r₀ f) : PolyI ℓ₀ r₀ (fun I => Nat.size (f I)) :=
  hf.mono fun _ _ _ _ I _ => size_le_self _

/-- A value below `2^g` has at most `g` bits. -/
theorem size_of_lt {X g : FpIn → ℕ} (hg : PolyI ℓ₀ r₀ g)
    (h : ∀ c₀ c₁ p₀ C I, FixI c₀ c₁ p₀ ℓ₀ r₀ C I → X I < 2 ^ g I) : PolyI ℓ₀ r₀ (fun I => Nat.size (X I)) :=
  hg.mono fun c₀ c₁ p₀ C I hI => Nat.size_le.2 (h c₀ c₁ p₀ C I hI)

theorem size_of_le {X g : FpIn → ℕ} (hg : PolyI ℓ₀ r₀ g)
    (h : ∀ c₀ c₁ p₀ C I, FixI c₀ c₁ p₀ ℓ₀ r₀ C I → X I ≤ 2 ^ g I) : PolyI ℓ₀ r₀ (fun I => Nat.size (X I)) :=
  (hg.add (const 1)).mono fun c₀ c₁ p₀ C I hI =>
    Nat.size_le.2 ((h c₀ c₁ p₀ C I hI).trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))

end PolyI

/-! ### The basic quantities -/

theorem poly_m : PolyI ℓ₀ r₀ (fun I => I.m) := PolyI.n.mono fun _ _ _ _ I hI => hI.2.2.2.2.2.hmn

theorem poly_j' : PolyI ℓ₀ r₀ (fun I => I.j') :=
  ((PolyI.p.add (PolyI.p0.mul poly_m)).add PolyI.c1).mono fun _ _ _ _ I _ => by
    show I.p + I.p₀ * I.m + I.c₁ ≤ _; exact le_rfl

theorem poly_Pp : PolyI ℓ₀ r₀ (fun I => I.Pp) :=
  ((poly_j'.add poly_m).add (PolyI.const 6)).mono fun _ _ _ _ I _ => le_rfl

theorem poly_P0 : PolyI ℓ₀ r₀ (fun I => I.P0) := (PolyI.p.add (PolyI.const 10)).mono fun _ _ _ _ I _ => le_rfl

/-- `coinK` at the β* precision. -/
theorem poly_K0 : PolyI ℓ₀ r₀ (fun I => coinK I.c₀ I.n I.j') :=
  (((poly_j'.add PolyI.n).add PolyI.c0).add (PolyI.const 8)).mono fun _ _ _ _ I _ => by
    show I.j' + I.n + I.c₀ + 8 ≤ _; exact le_rfl

end Poly


/-! ### Size arithmetic -/

theorem size_mul_le' (x y : ℕ) : Nat.size (x * y) ≤ Nat.size x + Nat.size y := by
  rw [Nat.size_le, pow_add]
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  exact Nat.mul_lt_mul'' (Nat.lt_size_self x) (Nat.lt_size_self y)

theorem size_pow_le' (x k : ℕ) : Nat.size (x ^ k) ≤ k * Nat.size x + 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; have := size_mul_le' (x ^ k) x; rw [Nat.succ_mul]; omega

theorem size_two_pow' (k : ℕ) : Nat.size (2 ^ k) ≤ k + 1 := Nat.size_le.2 (Nat.pow_lt_pow_right (by norm_num) (by omega))

theorem size_add_le' (x y : ℕ) : Nat.size (x + y) ≤ max (Nat.size x) (Nat.size y) + 1 := by
  rw [Nat.size_le, pow_succ]
  have h1 := Nat.lt_size_self x; have h2 := Nat.lt_size_self y
  have e1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_left (Nat.size x) (Nat.size y))
  have e2 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_right (Nat.size x) (Nat.size y))
  omega

theorem size_le_of_le' {x y : ℕ} (h : x ≤ y) : Nat.size x ≤ Nat.size y := Nat.size_le_size h

section Poly2

variable {c₀ c₁ p₀ ℓ₀ r₀ : ℕ} {C : ℝ}

namespace PolyI

/-- Sizes of products. -/
theorem size_mul {f g : FpIn → ℕ} (hf : PolyI ℓ₀ r₀ (fun I => Nat.size (f I)))
    (hg : PolyI ℓ₀ r₀ (fun I => Nat.size (g I))) :
    PolyI ℓ₀ r₀ (fun I => Nat.size (f I * g I)) :=
  (hf.add hg).mono fun _ _ _ _ I _ => size_mul_le' _ _

/-- Sizes of powers. -/
theorem size_pow {f k : FpIn → ℕ} (hf : PolyI ℓ₀ r₀ (fun I => Nat.size (f I)))
    (hk : PolyI ℓ₀ r₀ k) : PolyI ℓ₀ r₀ (fun I => Nat.size (f I ^ k I)) :=
  ((hk.mul hf).add (const 1)).mono fun _ _ _ _ I _ => size_pow_le' _ _

theorem size_add {f g : FpIn → ℕ} (hf : PolyI ℓ₀ r₀ (fun I => Nat.size (f I)))
    (hg : PolyI ℓ₀ r₀ (fun I => Nat.size (g I))) :
    PolyI ℓ₀ r₀ (fun I => Nat.size (f I + g I)) :=
  ((hf.add hg).add (const 1)).mono fun _ _ _ _ I _ => (size_add_le' _ _).trans (by omega)

theorem size_two_pow {k : FpIn → ℕ} (hk : PolyI ℓ₀ r₀ k) :
    PolyI ℓ₀ r₀ (fun I => Nat.size (2 ^ k I)) :=
  (hk.add (const 1)).mono fun _ _ _ _ I _ => size_two_pow' _

theorem size_const (k : ℕ) : PolyI ℓ₀ r₀ (fun _ => Nat.size k) := const _

end PolyI

/-! ### The parameters' sizes -/

theorem poly_Ew : PolyI ℓ₀ r₀ (fun I => Nat.size I.Ew) := by
  refine PolyI.size_of_le (g := fun I => I.P.Q + (I.P.W + 1) * I.P.N + I.P.N) ?_ fun _ _ _ _ I hI => ?_
  · refine ((((PolyI.const 250).mul poly_K0).add (((PolyI.const 252).mul poly_K0).add (PolyI.const 1) |>.mul
      ((PolyI.const 324).mul poly_K0))).add ((PolyI.const 324).mul poly_K0)).mono fun _ _ _ _ I hI => ?_
    have hmn := hI.2.2.2.2.2.hmn
    have h1 := bQ_le (c₀ := I.c₀) (j := I.j') hmn
    have h2 := bN_le (c₀ := I.c₀) (j := I.j') hmn
    have h3 := bW_le (c₀ := I.c₀) (j := I.j') hmn
    have e : I.P = bP I.c₀ I.m (cbP I.m I.j') := rfl
    rw [e]
    show bQ I.c₀ I.m (cbP I.m I.j') + ((bP I.c₀ I.m (cbP I.m I.j')).W + 1) * bN I.c₀ I.m (cbP I.m I.j') +
      bN I.c₀ I.m (cbP I.m I.j') ≤ _
    have h4 := Nat.mul_le_mul (Nat.add_le_add_right h3 1) h2
    omega
  · unfold FpIn.Ew
    exact expB_le_pow _ _ _ _ (by rw [pow_succ]; have := Nat.one_le_two_pow (n := I.P.W); omega)

theorem poly_Bd : PolyI ℓ₀ r₀ (fun I => Nat.size I.Bd) :=
  PolyI.size_of_le (g := fun I => 2 * (I.m * I.m + I.m * I.Pp))
    ((PolyI.const 2).mul ((poly_m.mul poly_m).add (poly_m.mul poly_Pp))) fun _ _ _ _ I _ => by
      unfold FpIn.Bd; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

theorem poly_tT : PolyI ℓ₀ r₀ (fun I => tT I.m I.ℓ₀) :=
  ((PolyI.const ℓ₀).mul (poly_m.mul poly_m)).mono fun _ _ _ _ I hI => by
    obtain ⟨-, -, -, h3, -⟩ := hI
    unfold tT; rw [h3]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

theorem poly_cnB : PolyI ℓ₀ r₀ (fun I => Nat.size (cnB I.ℓ₀ I.Pp)) := by
  unfold cnB
  refine PolyI.size_mul (PolyI.size_mul ?_ ?_) (PolyI.size_two_pow (poly_Pp.mul (PolyI.const (ℓ₀ + 1)) |>.mono ?_))
  · exact (PolyI.size_const (ℓ₀ + 2)).mono fun _ _ _ _ I hI => by rw [hI.2.2.2.1]
  · exact (PolyI.size_pow (PolyI.size_const (4 * ℓ₀ + 4)) (PolyI.const ℓ₀)).mono fun _ _ _ _ I hI => by rw [hI.2.2.2.1]
  · intro _ _ _ _ I hI; rw [hI.2.2.2.1]

theorem poly_Xmu : PolyI ℓ₀ r₀ (fun I => Nat.size I.Xmu) := by
  unfold FpIn.Xmu tmB
  have hB := poly_Bd (ℓ₀ := ℓ₀) (r₀ := r₀)
  have hr : PolyI ℓ₀ r₀ (fun I => I.r₀) := (PolyI.const r₀).mono fun _ _ _ _ I hI => by rw [hI.2.2.2.2.1]
  have hl : PolyI ℓ₀ r₀ (fun I => I.ℓ₀) := (PolyI.const ℓ₀).mono fun _ _ _ _ I hI => by rw [hI.2.2.2.1]
  refine PolyI.size_mul (PolyI.size_pow poly_tT.size hr) (PolyI.size_mul (PolyI.size_mul (PolyI.size_mul
    (PolyI.size_pow poly_cnB hr) (PolyI.size_pow hB (hr.mul hl))) (PolyI.size_pow (PolyI.size_pow hl.size hl) hr))
    (PolyI.size_pow (PolyI.size_mul (hr.mul hl).size (PolyI.size_mul (PolyI.size_const 4) hB)) (hr.mul hl)))

theorem poly_pnZ : PolyI ℓ₀ r₀ (fun I => Nat.size (pnZ I.Pp).natAbs) :=
  PolyI.size_of_le (g := fun I => 2 * (I.Pp * I.Pp + 12 * I.Pp + 3))
    ((PolyI.const 2).mul (((poly_Pp.mul poly_Pp).add ((PolyI.const 12).mul poly_Pp)).add (PolyI.const 3)))
    fun _ _ _ _ I _ => by
      have h := pnZ_abs_le I.Pp
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at h
      have : ((pnZ I.Pp).natAbs : ℤ) ≤ ((2 ^ (2 * (I.Pp * I.Pp + 12 * I.Pp + 3)) : ℕ) : ℤ) := by
        rw [Int.natCast_natAbs]; exact h
      exact_mod_cast this

theorem poly_pdN : PolyI ℓ₀ r₀ (fun I => Nat.size (pdN I.Pp)) :=
  PolyI.size_of_le (g := fun I => 2 * (I.Pp * I.Pp + 11 * I.Pp))
    ((PolyI.const 2).mul ((poly_Pp.mul poly_Pp).add ((PolyI.const 11).mul poly_Pp)))
    fun _ _ _ _ I _ => by
      have h := pdN_le I.Pp
      rwa [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul] at h

theorem poly_Bc : PolyI ℓ₀ r₀ (fun I => I.Bc) :=
  ((poly_m.mul ((((PolyI.const 2).mul (poly_Pp.mul poly_Pp)).add ((PolyI.const 30).mul poly_Pp)).add
    (poly_m.add (PolyI.const 2)))).add (poly_P0.add (PolyI.const 1))).mono fun _ _ _ _ I _ => by
      unfold FpIn.Bc; apply le_of_eq; ring

end Poly2


/-! ### The exponent -/

/-- `XE` is polynomial in `m`. -/
theorem XE_poly (C : ℝ) (ℓ₀ r₀ : ℕ) : ∃ K q : ℕ, ∀ m, 7 ≤ m → XE C m ℓ₀ r₀ ≤ K * (m + 2) ^ q + 2 := by
  have hpb : PolyBd (fun n : ℕ => expoB C (n + 7) ℓ₀ r₀) := by
    unfold expoB
    exact PolyBd.sum' _ fun r _ => (PolyBd.const _ (cumC_nonneg r)).mul ((pb_MB C ℓ₀ r₀).pow r)
  obtain ⟨-, K, q, hK⟩ := hpb
  refine ⟨K, q, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 7 := ⟨m - 7, by omega⟩
  have h1 := hK k
  have h2 : ((k : ℝ) + 2) ^ q ≤ ((k + 7 + 2 : ℕ) : ℝ) ^ q := by
    gcongr; push_cast; linarith
  have h3 : expoB C (k + 7) ℓ₀ r₀ ≤ ((K * (k + 7 + 2) ^ q : ℕ) : ℝ) := by
    push_cast; push_cast at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg K))
  unfold XE
  have := Nat.ceil_le.2 h3
  omega

section Expo

variable {c₀ c₁ p₀ ℓ₀ r₀ : ℕ} {C : ℝ}

theorem natDiv_le_XE {I : FpIn} (H : I.Inp C) : I.NE.natAbs / I.DE.toNat ≤ XE C I.m I.ℓ₀ I.r₀ := by
  have h := fpNE_natDiv_le H.hm H.ht H.hC H.hℓ I.r₀ I.Lf H.hL I.p
  rwa [I.fpNE_eq (by have := H.hm; omega) H.hℓ3, I.fpDE_eq] at h

theorem poly_nd : PolyI ℓ₀ r₀ (fun I => I.NE.natAbs / I.DE.toNat) := by
  refine ⟨0, fun c₀ c₁ p₀ C => ?_⟩
  obtain ⟨K, q, hK⟩ := XE_poly C ℓ₀ r₀
  refine ⟨K * 2 ^ q + 2, q, fun I hI => ?_⟩
  obtain ⟨-, -, -, h3, h4, H⟩ := hI
  have h1 := natDiv_le_XE H
  have h2 := hK I.m H.hm
  rw [h3, h4] at h1
  have hmn := H.hmn
  have e1 : (I.m + 2) ^ q ≤ 2 ^ q * (I.n + 1) ^ q := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) q
  have e2 : 1 ≤ (I.n + 1) ^ q := Nat.one_le_pow _ _ (by omega)
  have e3 := Nat.mul_le_mul_left K e1
  simp only [pow_zero, mul_one]
  nlinarith

theorem poly_eNe : PolyI ℓ₀ r₀ (fun I => eNe I.NE I.DE I.P0) :=
  (((PolyI.const 6).mul (poly_nd.add (PolyI.const 1))).add poly_P0).mono fun _ _ _ _ I _ => by
    unfold eNe; exact le_rfl

theorem poly_eQe : PolyI ℓ₀ r₀ (fun I => eQe I.NE I.DE I.P0) :=
  (poly_eNe.add poly_P0).mono fun _ _ _ _ I _ => le_rfl

theorem poly_Kf : PolyI ℓ₀ r₀ (fun I => I.Kf) := by
  have hr : PolyI ℓ₀ r₀ (fun I => I.r₀) := (PolyI.const r₀).mono fun _ _ _ _ I hI => by rw [hI.2.2.2.2.1]
  have hl : PolyI ℓ₀ r₀ (fun I => I.ℓ₀) := (PolyI.const ℓ₀).mono fun _ _ _ _ I hI => by rw [hI.2.2.2.1]
  exact ((((((((((hr.mul hl).add hl).add (PolyI.const 3)).add (poly_Pp.mul (hl.add (PolyI.const 2)))).add
    ((hl.add hr).add (PolyI.const 1))).add poly_eQe).add ((PolyI.const 2).mul poly_Pp)).add PolyI.n).add
    poly_P0).add poly_Bc).mono fun _ _ _ _ I _ => le_rfl

/-- The exponent's denominator, as a natural number. -/
theorem DE_natAbs (I : FpIn) : I.DE.natAbs =
    (I.D.natAbs ^ (I.ℓ₀ / 2) * I.ℓ₀.factorial) ^ I.r₀ * I.r₀.factorial := by
  unfold FpIn.DE IM.CumAux.denE IM.CumAux.denM
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast]

theorem poly_DE : PolyI ℓ₀ r₀ (fun I => Nat.size I.DE.natAbs) := by
  have hl : PolyI ℓ₀ r₀ (fun I => I.ℓ₀) := (PolyI.const ℓ₀).mono fun _ _ _ _ I hI => by rw [hI.2.2.2.1]
  have hr : PolyI ℓ₀ r₀ (fun I => I.r₀) := (PolyI.const r₀).mono fun _ _ _ _ I hI => by rw [hI.2.2.2.2.1]
  have hD : PolyI ℓ₀ r₀ (fun I => Nat.size I.D.natAbs) := poly_Bd.mono fun _ _ _ _ I hI => by
    have h := hI.2.2.2.2.2.D_le
    rw [Int.abs_eq_natAbs] at h
    exact Nat.size_le_size (by exact_mod_cast h)
  have hlf : PolyI ℓ₀ r₀ (fun I => Nat.size I.ℓ₀.factorial) :=
    (PolyI.const (Nat.size ℓ₀.factorial)).mono fun _ _ _ _ I hI => by rw [hI.2.2.2.1]
  have hrf : PolyI ℓ₀ r₀ (fun I => Nat.size I.r₀.factorial) :=
    (PolyI.const (Nat.size r₀.factorial)).mono fun _ _ _ _ I hI => by rw [hI.2.2.2.2.1]
  have hl2 : PolyI ℓ₀ r₀ (fun I => I.ℓ₀ / 2) := (PolyI.const ℓ₀).mono fun _ _ _ _ I hI => by
    rw [hI.2.2.2.1]; exact Nat.div_le_self _ _
  exact (PolyI.size_mul (PolyI.size_pow (PolyI.size_mul (PolyI.size_pow hD hl2) hlf) hr) hrf).mono
    fun _ _ _ _ I _ => by rw [DE_natAbs]


theorem NE_le {I : FpIn} (H : I.Inp C) : I.NE.natAbs ≤ (I.NE.natAbs / I.DE.toNat + 1) * I.DE.natAbs := by
  have hD := H.DE_pos
  have e : I.DE.toNat = I.DE.natAbs := by omega
  rw [e]
  have h0 : 0 < I.DE.natAbs := by omega
  have := Nat.lt_div_mul_add (a := I.NE.natAbs) h0
  nlinarith

theorem poly_NE : PolyI ℓ₀ r₀ (fun I => Nat.size I.NE.natAbs) :=
  (PolyI.size_mul (poly_nd.add (PolyI.const 1)).size poly_DE).mono fun _ _ _ _ I hI =>
    Nat.size_le_size (NE_le hI.2.2.2.2.2)

theorem eZ_le {I : FpIn} (H : I.Inp C) :
    eZ I.NE I.DE I.P0 + 1 ≤ 2 ^ (Nat.size (I.NE.natAbs / I.DE.toNat + 2) + eQe I.NE I.DE I.P0) := by
  have hD := H.DE_pos
  have e : I.DE.toNat = I.DE.natAbs := by omega
  have h0 : 0 < I.DE.natAbs := by omega
  have hN := NE_le H
  set X := I.NE.natAbs / I.DE.toNat
  set Q := eQe I.NE I.DE I.P0
  have h1 : eZ I.NE I.DE I.P0 ≤ (X + 1) * 2 ^ Q := by
    unfold eZ; rw [e]
    refine Nat.div_le_of_le_mul ?_
    calc I.NE.natAbs * 2 ^ Q ≤ (X + 1) * I.DE.natAbs * 2 ^ Q := Nat.mul_le_mul_right _ hN
      _ = I.DE.natAbs * ((X + 1) * 2 ^ Q) := by ring
  have h2 : X + 2 ≤ 2 ^ Nat.size (X + 2) := (Nat.lt_size_self _).le
  have h3 : 1 ≤ 2 ^ Q := Nat.one_le_two_pow
  calc eZ I.NE I.DE I.P0 + 1 ≤ (X + 2) * 2 ^ Q := by nlinarith
    _ ≤ 2 ^ Nat.size (X + 2) * 2 ^ Q := Nat.mul_le_mul_right _ h2
    _ = _ := by rw [pow_add]

/-- The exponent's `expB`: `2^{Qe + w Ne + Ne}`. -/
theorem expB_expo_le {I : FpIn} (H : I.Inp C) :
    expB (eQe I.NE I.DE I.P0) (eZ I.NE I.DE I.P0) (eNe I.NE I.DE I.P0) ≤
      2 ^ (eQe I.NE I.DE I.P0 + (Nat.size (I.NE.natAbs / I.DE.toNat + 2) + eQe I.NE I.DE I.P0) *
        eNe I.NE I.DE I.P0 + eNe I.NE I.DE I.P0) :=
  expB_le_pow _ _ _ _ (eZ_le H)

theorem poly_expB : PolyI ℓ₀ r₀
    (fun I => Nat.size (expB (eQe I.NE I.DE I.P0) (eZ I.NE I.DE I.P0) (eNe I.NE I.DE I.P0))) :=
  PolyI.size_of_le ((poly_eQe.add (((poly_nd.add (PolyI.const 2)).size.add poly_eQe).mul poly_eNe)).add poly_eNe)
    fun _ _ _ _ I hI => expB_expo_le hI.2.2.2.2.2

theorem poly_eF : PolyI ℓ₀ r₀ (fun I => Nat.size I.eF) :=
  poly_expB.mono fun _ _ _ _ I _ => Nat.size_le_size (expFix_le_expB _ _ _)

theorem poly_En : PolyI ℓ₀ r₀ (fun I => Nat.size I.En) :=
  ((PolyI.size_two_pow poly_eQe).add poly_eF).mono fun _ _ _ _ I _ => by
    unfold FpIn.En eEn; split_ifs
    · omega
    · exact le_add_left le_rfl

theorem poly_Ed : PolyI ℓ₀ r₀ (fun I => Nat.size I.Ed) :=
  ((PolyI.size_two_pow poly_eQe).add poly_eF).mono fun _ _ _ _ I _ => by
    unfold FpIn.Ed eEd; split_ifs
    · exact le_add_left le_rfl
    · omega


/-! ### `M̃`, `det · (2π)^m`, the square root's argument -/

theorem prod_range_le_pow {m B : ℕ} {f : ℕ → ℕ} (h : ∀ i < m, f i ≤ B) : ∏ i ∈ range m, f i ≤ B ^ m := by
  have := Finset.prod_le_pow_card (range m) f B (fun i hi => h i (mem_range.1 hi))
  rwa [card_range] at this

theorem mt_le {I : FpIn} (H : I.Inp C) : I.Mn ≤ (2 * I.Ew * I.Ew + 1) ^ (I.m * I.m) * I.Ew ^ (I.m * I.n) ∧
    I.Md ≤ (2 * I.Ew * I.Ew + 1) ^ (I.m * I.m) * I.Ew ^ (I.m * I.n) := by
  have hw := H.w_le
  have hb := H.bW_le
  have hy := H.y_le
  have hE1 : 1 ≤ I.Ew := I.bW_pos.trans hb
  have hpy : ∀ (z : ℕ → ℕ), (∀ j < I.m, z j ≤ I.Ew) → ∏ j ∈ range I.m, z j ^ I.y j ≤ I.Ew ^ (I.m * I.n) := by
    intro z hz
    calc ∏ j ∈ range I.m, z j ^ I.y j ≤ ∏ _j ∈ range I.m, I.Ew ^ I.n :=
          prod_le_prod' fun j hj => (Nat.pow_le_pow_left (hz j (mem_range.1 hj)) _).trans
            (Nat.pow_le_pow_right (by omega) (hy j))
      _ = I.Ew ^ (I.m * I.n) := by rw [prod_const, card_range, ← pow_mul, mul_comm]
  have hpp : ∀ (g : ℕ → ℕ → ℕ), (∀ i < I.m, ∀ k < I.m, g i k ≤ 2 * I.Ew * I.Ew + 1) →
      ∏ i ∈ range I.m, ∏ k ∈ range I.m, g i k ≤ (2 * I.Ew * I.Ew + 1) ^ (I.m * I.m) := by
    intro g hg
    calc ∏ i ∈ range I.m, ∏ k ∈ range I.m, g i k ≤ ∏ _i ∈ range I.m, (2 * I.Ew * I.Ew + 1) ^ I.m :=
          prod_le_prod' fun i hi => prod_range_le_pow fun k hk => hg i (mem_range.1 hi) k hk
      _ = _ := by rw [prod_const, card_range, ← pow_mul]
  constructor
  · unfold FpIn.Mn mnN
    refine Nat.mul_le_mul (hpp _ fun i hi k hk => ?_) (hpy _ fun j _ => hb)
    split_ifs
    · have := Nat.mul_le_mul hb hb; have := Nat.mul_le_mul (hw i hi) (hw k hk); nlinarith
    · omega
  · unfold FpIn.Md mdN
    refine Nat.mul_le_mul (hpp _ fun i hi k hk => ?_) (hpy _ hw)
    split_ifs
    · have := Nat.mul_le_mul hb hb; nlinarith
    · omega

theorem poly_mtB : PolyI ℓ₀ r₀
    (fun I => Nat.size ((2 * I.Ew * I.Ew + 1) ^ (I.m * I.m) * I.Ew ^ (I.m * I.n))) :=
  PolyI.size_mul (PolyI.size_pow (PolyI.size_add (PolyI.size_mul (PolyI.size_mul (PolyI.size_const 2) poly_Ew)
    poly_Ew) (PolyI.size_const 1)) (poly_m.mul poly_m)) (PolyI.size_pow poly_Ew (poly_m.mul PolyI.n))

theorem poly_Mn : PolyI ℓ₀ r₀ (fun I => Nat.size I.Mn) :=
  poly_mtB.mono fun _ _ _ _ I hI => Nat.size_le_size (mt_le hI.2.2.2.2.2).1

theorem poly_Md : PolyI ℓ₀ r₀ (fun I => Nat.size I.Md) :=
  poly_mtB.mono fun _ _ _ _ I hI => Nat.size_le_size (mt_le hI.2.2.2.2.2).2

theorem poly_D : PolyI ℓ₀ r₀ (fun I => Nat.size I.D.natAbs) := poly_Bd.mono fun _ _ _ _ I hI => by
  have h := hI.2.2.2.2.2.D_le
  rw [Int.abs_eq_natAbs] at h
  exact Nat.size_le_size (by exact_mod_cast h)

theorem poly_Vn : PolyI ℓ₀ r₀ (fun I => Nat.size I.Vn) :=
  (PolyI.size_mul poly_D (PolyI.size_pow (PolyI.size_mul (PolyI.size_const 2) poly_pnZ) poly_m)).mono fun _ _ _ _ I _ => by
    refine Nat.size_le_size ?_
    unfold FpIn.Vn
    have : (I.D * (2 * pnZ I.Pp) ^ I.m).toNat ≤ (I.D * (2 * pnZ I.Pp) ^ I.m).natAbs := by omega
    refine this.trans (le_of_eq ?_)
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul]; rfl

theorem poly_Vd : PolyI ℓ₀ r₀ (fun I => Nat.size I.Vd) :=
  (PolyI.size_pow (PolyI.size_mul (PolyI.size_pow (PolyI.size_const 4) poly_Pp) poly_pdN) poly_m).mono
    fun _ _ _ _ I _ => le_rfl

theorem poly_S : PolyI ℓ₀ r₀ (fun I => Nat.size I.S) :=
  (PolyI.size_mul (PolyI.size_mul poly_Vn poly_Vd) (PolyI.size_pow (PolyI.size_const 4) poly_P0)).mono
    fun _ _ _ _ I _ => le_rfl


/-! ### The value exponent and the offset exponent -/

theorem poly_l : PolyI ℓ₀ r₀ (fun I => I.ℓ₀) := (PolyI.const ℓ₀).mono fun _ _ _ _ I hI => by rw [hI.2.2.2.1]
theorem poly_r : PolyI ℓ₀ r₀ (fun I => I.r₀) := (PolyI.const r₀).mono fun _ _ _ _ I hI => by rw [hI.2.2.2.2.1]

theorem poly_Λ : PolyI ℓ₀ r₀ (fun I => I.Λ) := by
  have hl := poly_l (ℓ₀ := ℓ₀) (r₀ := r₀)
  have hr := poly_r (ℓ₀ := ℓ₀) (r₀ := r₀)
  have t1 : PolyI ℓ₀ r₀ _ := poly_Kf.size (ℓ₀ := ℓ₀) (r₀ := r₀)
  have t2 : PolyI ℓ₀ r₀ _ := PolyI.size_pow poly_tT.size (hr.add (PolyI.const 1))
  have t3 : PolyI ℓ₀ r₀ _ := PolyI.size_mul (PolyI.size_const 4) poly_Bd
  have t4 : PolyI ℓ₀ r₀ _ := PolyI.size_pow (PolyI.size_mul (hr.mul hl).size t3) (hr.mul hl)
  have t5 : PolyI ℓ₀ r₀ _ := PolyI.size_pow (((PolyI.const 4).mul hl).add (PolyI.const 6)).size hl
  have t6 : PolyI ℓ₀ r₀ _ := PolyI.size_pow ((((hr.mul hl).add hl).add (PolyI.const 3))).size (PolyI.const 2)
  have t7 : PolyI ℓ₀ r₀ _ := PolyI.size_pow (PolyI.size_mul (PolyI.size_two_pow hr) poly_Xmu) hr
  have t10 : PolyI ℓ₀ r₀ _ := ((((poly_j'.add PolyI.p0).add PolyI.c1).add poly_m).add (PolyI.const 10)).size
  have t12 : PolyI ℓ₀ r₀ (fun I => Nat.size I.DE.toNat) := poly_DE.mono fun _ _ _ _ I _ =>
    Nat.size_le_size (by omega)
  have t18 : PolyI ℓ₀ r₀ _ := ((PolyI.const 239).add poly_Pp).size
  have t19 : PolyI ℓ₀ r₀ _ := (((poly_m.add poly_Pp).add poly_P0).add (PolyI.const 30)).size
  have t20 : PolyI ℓ₀ r₀ _ := ((PolyI.const 6).add poly_P0).size
  have t21 : PolyI ℓ₀ r₀ _ := ((hl.add hr).add (PolyI.const 1)).size
  refine ((((((((((((((((((((((((((((((t1.add t2).add t3).add t4).add t5).add t6).add t7).add poly_Xmu).add
    poly_Bd).add t10).add poly_NE).add t12).add (PolyI.size_two_pow poly_eQe)).add poly_eF).add poly_pnZ).add
    poly_pdN).add poly_Ew).add poly_Mn).add poly_Md).add poly_En).add poly_Ed).add poly_Vn).add poly_Vd).add
    poly_S).add (PolyI.size_two_pow poly_Bc)).add t18).add t19).add t20).add t21).add poly_Pp).add
    ((hr.mul hl).add (PolyI.const 3))).mono fun _ _ _ _ I hI => ?_
  obtain ⟨-, h1, h2, -⟩ := hI
  unfold FpIn.Λ
  simp only [h1, h2]
  omega


/-- The expressions' factors with the constants explicit. -/
def WAsC (ℓ₀ r₀ c₁ p₀ K : ℕ) : ℕ := (cvEnt ℓ₀ r₀).WA K + (hEnt (r₀ * ℓ₀)).WA K + (termE ℓ₀).WA K + powEnt.WA K +
  (tpEnt ℓ₀).WA K + (bpcEnt ℓ₀).WA K + (termE ℓ₀).W K + kapEnt.WA K + (numEE ℓ₀ r₀).WA K +
  (denEE ℓ₀ r₀).WA K + (p0E c₁ p₀).WA K + bcE.WA K + neE.WA K + p2E.WA K + zE.WA K + enE.WA K +
  edE.WA K + pnE.WA K + pdE.WA K + vnE.WA K + vdE.WA K + mnE.WA K + mdE.WA K + sE.WA K + fnE.WA K + fdE.WA K +
  sq0E.WA K + hlfE.WA K + stE.WA K + 4

theorem sum_WA_le {a b : ℕ} {K : ℕ} (hK : 1 ≤ K) : ∀ l : List (Ex a b),
    (l.map (fun e => e.WA K)).sum ≤ (l.map (fun e => e.WA 1)).sum * K ^ (l.map Ex.dgA).sum
  | [] => by simp
  | e :: l => by
    have h1 := Ex.WA_le hK e
    have h2 := sum_WA_le hK l
    simp only [List.map_cons, List.sum_cons]
    have p1 : K ^ e.dgA ≤ K ^ (e.dgA + (l.map Ex.dgA).sum) := Nat.pow_le_pow_right hK (by omega)
    have p2 : K ^ (l.map Ex.dgA).sum ≤ K ^ (e.dgA + (l.map Ex.dgA).sum) := Nat.pow_le_pow_right hK (by omega)
    have q1 := Nat.mul_le_mul_left (e.WA 1) p1
    have q2 := Nat.mul_le_mul_left ((l.map (fun e => e.WA 1)).sum) p2
    nlinarith

/-- The expressions behind `WAs`, except `termE`'s `W`. -/
def wList (ℓ₀ r₀ c₁ p₀ : ℕ) : List (Ex 96 24) := [cvEnt ℓ₀ r₀, hEnt (r₀ * ℓ₀), termE ℓ₀, powEnt, tpEnt ℓ₀,
  bpcEnt ℓ₀, kapEnt, numEE ℓ₀ r₀, denEE ℓ₀ r₀, p0E c₁ p₀, bcE, neE, p2E, zE, enE, edE, pnE, pdE, vnE, vdE, mnE,
  mdE, sE, fnE, fdE, sq0E, hlfE, stE]

theorem WAsC_eq (ℓ₀ r₀ c₁ p₀ K : ℕ) : WAsC ℓ₀ r₀ c₁ p₀ K =
    ((wList ℓ₀ r₀ c₁ p₀).map (fun e => e.WA K)).sum + (termE ℓ₀).W K + 4 := by
  simp only [WAsC, wList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

theorem WAsC_le (ℓ₀ r₀ c₁ p₀ : ℕ) {K : ℕ} (hK : 1 ≤ K) :
    WAsC ℓ₀ r₀ c₁ p₀ K ≤ WAsC ℓ₀ r₀ c₁ p₀ 1 * K ^ (((wList ℓ₀ r₀ c₁ p₀).map Ex.dgA).sum + (termE ℓ₀).dg) := by
  rw [WAsC_eq, WAsC_eq]
  set D := ((wList ℓ₀ r₀ c₁ p₀).map Ex.dgA).sum
  set d := (termE ℓ₀).dg
  have h1 := sum_WA_le hK (wList ℓ₀ r₀ c₁ p₀)
  have h2 := Ex.W_le hK (termE ℓ₀)
  have p1 : K ^ D ≤ K ^ (D + d) := Nat.pow_le_pow_right hK (by omega)
  have p2 : K ^ d ≤ K ^ (D + d) := Nat.pow_le_pow_right hK (by omega)
  have p3 : 1 ≤ K ^ (D + d) := Nat.one_le_pow _ _ hK
  have q1 := Nat.mul_le_mul_left (((wList ℓ₀ r₀ c₁ p₀).map (fun e => e.WA 1)).sum) p1
  have q2 := Nat.mul_le_mul_left ((termE ℓ₀).W 1) p2
  nlinarith

theorem wList_dgA (ℓ₀ r₀ c₁ p₀ : ℕ) :
    ((wList ℓ₀ r₀ c₁ p₀).map Ex.dgA).sum = ((wList ℓ₀ r₀ 0 0).map Ex.dgA).sum := rfl

theorem poly_WAs : PolyI ℓ₀ r₀ (fun I => I.WAs I.Kf) :=
  ((PolyI.cst (fun _ c₁ p₀ => WAsC ℓ₀ r₀ c₁ p₀ 1)).mul (poly_Kf.pow (((wList ℓ₀ r₀ 0 0).map Ex.dgA).sum +
    (termE ℓ₀).dg))).mono fun _ _ _ _ I hI => by
    obtain ⟨-, -, -, h3, h4, -⟩ := hI
    have e : I.WAs I.Kf = WAsC I.ℓ₀ I.r₀ I.c₁ I.p₀ I.Kf := rfl
    show _ ≤ WAsC ℓ₀ r₀ I.c₁ I.p₀ 1 * _
    rw [e, h3, h4, ← wList_dgA ℓ₀ r₀ I.c₁ I.p₀]
    exact WAsC_le ℓ₀ r₀ I.c₁ I.p₀ (by unfold FpIn.Kf; omega)

theorem factorial_size (m : ℕ) : Nat.size m.factorial ≤ m * Nat.size m + 1 :=
  (Nat.size_le_size (Nat.factorial_le_pow m)).trans (size_pow_le' m m)

theorem poly_fact : PolyI ℓ₀ r₀ (fun I => Nat.size I.m.factorial) :=
  ((poly_m.mul poly_m.size).add (PolyI.const 1)).mono fun _ _ _ _ I _ => factorial_size _

/-- **The offset exponent is polynomial.** -/
theorem poly_κ : PolyI ℓ₀ r₀ (fun I => I.κ) := by
  have h2P : PolyI ℓ₀ r₀ (fun I => Nat.size (2 ^ I.Pp)) := PolyI.size_two_pow poly_Pp
  have hEE : PolyI ℓ₀ r₀ (fun I => Nat.size (I.Ew * I.Ew)) := PolyI.size_mul poly_Ew poly_Ew
  have hmm : PolyI ℓ₀ r₀ (fun I => Nat.size (I.m * I.m)) := (poly_m.mul poly_m).size
  have hPP : PolyI ℓ₀ r₀ (fun I => Nat.size (I.m * (2 ^ I.Pp * 2 ^ I.Pp))) :=
    PolyI.size_mul poly_m.size (PolyI.size_mul h2P h2P)
  have t1 : PolyI ℓ₀ r₀ (fun I => Nat.size (I.m + 1)) := (poly_m.add (PolyI.const 1)).size
  have t3 : PolyI ℓ₀ r₀ (fun I => Nat.size (2 ^ I.Pp * (I.Ew * I.Ew) + 2 * (I.Ew * I.Ew) + I.m * I.m)) :=
    PolyI.size_add (PolyI.size_add (PolyI.size_mul h2P hEE) (PolyI.size_mul (PolyI.size_const 2) hEE)) hmm
  have t4 : PolyI ℓ₀ r₀ (fun I => Nat.size (I.m * (2 ^ I.Pp * 2 ^ I.Pp) + 2 ^ I.Pp + I.m * I.m + 2)) :=
    PolyI.size_add (PolyI.size_add (PolyI.size_add hPP h2P) hmm) (PolyI.size_const 2)
  have t5 : PolyI ℓ₀ r₀ (fun I => Nat.size (4 * I.m ^ 2 * (I.m * (2 ^ I.Pp * 2 ^ I.Pp)) ^ 2 *
      (I.m.factorial * (I.m * (2 ^ I.Pp * 2 ^ I.Pp)) ^ I.m) ^ 2 + 4)) :=
    PolyI.size_add (PolyI.size_mul (PolyI.size_mul (PolyI.size_mul (PolyI.size_const 4)
      (PolyI.size_pow poly_m.size (PolyI.const 2))) (PolyI.size_pow hPP (PolyI.const 2)))
      (PolyI.size_pow (PolyI.size_mul poly_fact (PolyI.size_pow hPP poly_m)) (PolyI.const 2))) (PolyI.size_const 4)
  have t7 : PolyI ℓ₀ r₀ (fun I => Nat.size (I.p + I.p₀ * I.m + I.c₁ + I.p₀)) :=
    (((PolyI.p.add (PolyI.p0.mul poly_m)).add PolyI.c1).add PolyI.p0).size
  have t8 : PolyI ℓ₀ r₀ (fun I => coinκ I.c₀ I.n I.j') :=
    (((PolyI.const (2 ^ 20)).mul (PolyI.n.add (PolyI.const 1))).mul (poly_K0.pow 2)).mono fun _ _ _ _ I _ => le_rfl
  refine ((((((((((poly_Λ.mul poly_WAs).add t1).add h2P).add t3).add t4).add t5).add poly_expB).add t7).add
    t8).add (PolyI.const 1)).mono fun _ _ _ _ I _ => ?_
  unfold FpIn.κ
  exact le_rfl

/-- The array bound is polynomial. -/
theorem poly_La : PolyI ℓ₀ r₀ (fun I => I.La) := by
  have hl := poly_l (ℓ₀ := ℓ₀) (r₀ := r₀)
  have hr := poly_r (ℓ₀ := ℓ₀) (r₀ := r₀)
  refine ((((((((PolyI.n.add (PolyI.const 1)).add (poly_m.mul poly_m)).add ((hr.mul hl).mul (hr.mul hl))).add
    (PolyI.const (twoPow (r₀ * ℓ₀)))).add (hl.mul (hl.add (PolyI.const 3)))).add (hr.mul hl)).add hr).add
    (PolyI.const 2)).mono fun _ _ _ _ I hI => ?_
  obtain ⟨-, -, -, h3, h4, -⟩ := hI
  unfold FpIn.La
  rw [h3, h4]


/-! ### The operation count -/

theorem poly_cb {e : FpIn → Ex 96 24} (d : ℕ) (hd : ∀ I, (e I).dk ≤ d)
    (hc : PolyI ℓ₀ r₀ (fun I => (e I).cb 1 1)) {K L : FpIn → ℕ} (hK : PolyI ℓ₀ r₀ K) (hL : PolyI ℓ₀ r₀ L)
    (hK1 : ∀ c₀ c₁ p₀ C I, FixI c₀ c₁ p₀ ℓ₀ r₀ C I → 1 ≤ K I)
    (hL1 : ∀ c₀ c₁ p₀ C I, FixI c₀ c₁ p₀ ℓ₀ r₀ C I → 1 ≤ L I) :
    PolyI ℓ₀ r₀ (fun I => (e I).cb (K I) (L I)) :=
  ((hc.mul (hK.pow d)).mul hL).mono fun c₀ c₁ p₀ C I hI =>
    (Ex.cb_le (hK1 c₀ c₁ p₀ C I hI) (hL1 c₀ c₁ p₀ C I hI) (e I)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (hK1 c₀ c₁ p₀ C I hI) (hd I))))

theorem Kf_pos (I : FpIn) : 1 ≤ I.Kf := by unfold FpIn.Kf; omega

/-- The β* rounds are polynomial. -/
theorem poly_T : PolyI ℓ₀ r₀ (fun I => I.T) := by
  have h3 : PolyI ℓ₀ r₀ (fun I => 81 ^ (I.c₀ + 1) * (2 * I.m + 1) ^ 7) :=
    (PolyI.cst fun c₀ _ _ => 81 ^ (c₀ + 1)).mul (((PolyI.const 2).mul poly_m).add (PolyI.const 1) |>.pow 7)
  refine (((((poly_K0.add ((PolyI.const 2).mul poly_K0)).add (PolyI.const 5)).mul ((PolyI.const 4).mul h3)).add
    (PolyI.const 1))).mono fun _ _ _ _ I hI => ?_
  obtain ⟨-, -, -, -, -, H⟩ := hI
  have hmn := H.hmn
  have hp := p_le (c₀ := I.c₀) (j := I.j') hmn
  have hb := two_pow_bA_le (c₀ := I.c₀) (j := I.j') hmn
  show bT I.c₀ I.m (cbP I.m I.j') + 1 ≤ _
  unfold bT
  -- `3^{2^{a+1}+2} ≤ 81^{c₀+1} (2m+1)^7`
  have ha : 2 ^ bA I.c₀ I.m ≤ 2 * (Nat.size I.m + I.c₀) + 1 := two_pow_size_le _
  have hs : 2 ^ Nat.size I.m ≤ 2 * I.m + 1 := two_pow_size_le _
  have e3 : 3 ^ (2 ^ (bA I.c₀ I.m + 1) + 2) ≤ 81 ^ (I.c₀ + 1) * (2 * I.m + 1) ^ 7 := by
    have h1 : 2 ^ (bA I.c₀ I.m + 1) + 2 ≤ 4 * Nat.size I.m + 4 * (I.c₀ + 1) := by rw [pow_succ]; omega
    calc 3 ^ (2 ^ (bA I.c₀ I.m + 1) + 2) ≤ 3 ^ (4 * Nat.size I.m + 4 * (I.c₀ + 1)) :=
          Nat.pow_le_pow_right (by norm_num) h1
      _ = 81 ^ Nat.size I.m * 81 ^ (I.c₀ + 1) := by rw [pow_add, pow_mul, pow_mul]; norm_num
      _ ≤ (2 ^ Nat.size I.m) ^ 7 * 81 ^ (I.c₀ + 1) := by
          refine Nat.mul_le_mul_right _ ?_
          rw [← pow_mul, mul_comm, pow_mul]
          exact Nat.pow_le_pow_left (by norm_num) _
      _ ≤ (2 * I.m + 1) ^ 7 * 81 ^ (I.c₀ + 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs _)
      _ = _ := by ring
  have e4 : cbP I.m I.j' + 2 ^ bA I.c₀ I.m + 4 ≤ coinK I.c₀ I.n I.j' + 2 * coinK I.c₀ I.n I.j' + 5 := by omega
  calc (cbP I.m I.j' + 2 ^ bA I.c₀ I.m + 4) * (4 * 3 ^ (2 ^ (bA I.c₀ I.m + 1) + 2)) + 1
      ≤ (coinK I.c₀ I.n I.j' + 2 * coinK I.c₀ I.n I.j' + 5) * (4 * (81 ^ (I.c₀ + 1) * (2 * I.m + 1) ^ 7)) + 1 := by
        gcongr
    _ = _ := rfl


/-- Closing `PolyI` goals built from `+`, `*`, powers, constants and known atoms. -/
macro "polyI" : tactic =>
  `(tactic| repeat' (first | with_reducible assumption | with_reducible apply PolyI.add |
    with_reducible apply PolyI.mul | with_reducible apply PolyI.pow | with_reducible exact PolyI.const _))

section Steps

variable {L : FpIn → ℕ} (hL : PolyI ℓ₀ r₀ L) (hL1 : ∀ c₀ c₁ p₀ C I, FixI c₀ c₁ p₀ ℓ₀ r₀ C I → 1 ≤ L I)
include hL hL1

theorem poly_parseS : PolyI ℓ₀ r₀ (fun I => parseS (L I) I.n) := by
  have hn := PolyI.n (ℓ₀ := ℓ₀) (r₀ := r₀)
  unfold parseS; polyI

theorem poly_roundS : PolyI ℓ₀ r₀ (fun I => roundS I.P I.m (L I)) := by
  have hK := poly_K0 (ℓ₀ := ℓ₀) (r₀ := r₀)
  have h : PolyI ℓ₀ r₀ (fun I => 40 + coinK I.c₀ I.n I.j' * (612 + 36 * L I + (180 +
      252 * coinK I.c₀ I.n I.j' * (412 + (100 + coinK I.c₀ I.n I.j' * (812 + 12 * L I +
      412 * (324 * coinK I.c₀ I.n I.j')))))) + coinK I.c₀ I.n I.j' * (272 + 24 * L I)) := by polyI
  refine h.mono fun _ _ _ _ I hI => ?_
  have hmn := hI.2.2.2.2.2.hmn
  have hN := bN_le (c₀ := I.c₀) (j := I.j') hmn
  have hW := bW_le (c₀ := I.c₀) (j := I.j') hmn
  have hm : I.m ≤ coinK I.c₀ I.n I.j' := by unfold coinK; omega
  have eP : I.P = bP I.c₀ I.m (cbP I.m I.j') := rfl
  unfold roundS; rw [eP]
  show 40 + I.m * (612 + 36 * L I + (180 + (bP I.c₀ I.m (cbP I.m I.j')).W * (412 + (100 + I.m * (812 + 12 * L I +
    412 * bN I.c₀ I.m (cbP I.m I.j')))))) + I.m * (272 + 24 * L I) ≤ _
  gcongr


theorem poly_cbK (e₀ : Ex 96 24) : PolyI ℓ₀ r₀ (fun I => e₀.cb I.Kf (L I)) :=
  poly_cb (e := fun _ => e₀) e₀.dk (fun _ => le_rfl) (PolyI.const _) poly_Kf hL (fun _ _ _ _ I _ => Kf_pos I) hL1

theorem poly_cbP : PolyI ℓ₀ r₀ (fun I => (p0E I.c₁ I.p₀).cb I.Kf (L I)) :=
  poly_cb (e := fun I => p0E I.c₁ I.p₀) (p0E 0 0).dk (fun _ => le_of_eq rfl)
    (PolyI.cst fun _ c₁ p₀ => (p0E c₁ p₀).cb 1 1) poly_Kf hL (fun _ _ _ _ I _ => Kf_pos I) hL1

theorem poly_preS : PolyI ℓ₀ r₀ (fun I => preS I.c₀ I.c₁ I.p₀ I.n I.E I.p (L I)) := by
  have hK := poly_K0 (ℓ₀ := ℓ₀) (r₀ := r₀)
  have hT := poly_T (ℓ₀ := ℓ₀) (r₀ := r₀)
  have hR := poly_roundS hL hL1
  have hP := poly_parseS hL hL1
  have h : PolyI ℓ₀ r₀ (fun I => parseS (L I) I.n + (240 + (((440 + coinK I.c₀ I.n I.j' * 282 +
      coinK I.c₀ I.n I.j' * 282) + (1060 + (coinK I.c₀ I.n I.j' + 2) * 92) + (380 + (252 * coinK I.c₀ I.n I.j' +
      250 * coinK I.c₀ I.n I.j' + (250 * coinK I.c₀ I.n I.j' + coinK I.c₀ I.n I.j')) * 92) +
      (860 + (coinK I.c₀ I.n I.j' + (coinK I.c₀ I.n I.j' + 1) + (2 * (2 * coinK I.c₀ I.n I.j' + 1) + 2)) * 92) +
      (180 + (coinK I.c₀ I.n I.j' + 1) * 92)) + (400 + 324 * coinK I.c₀ I.n I.j' * 412 +
      coinK I.c₀ I.n I.j' * (172 + 12 * L I) + I.T * (roundS I.P I.m (L I) + 12))))) := by polyI
  refine h.mono fun _ _ _ _ I hI => ?_
  have hmn := hI.2.2.2.2.2.hmn
  have hN := bN_le (c₀ := I.c₀) (j := I.j') hmn
  have hW := bW_le (c₀ := I.c₀) (j := I.j') hmn
  have hQ := bQ_le (c₀ := I.c₀) (j := I.j') hmn
  have hA := bA_le (c₀ := I.c₀) (j := I.j') hmn
  have hL0 := bL0_le (c₀ := I.c₀) (j := I.j') hmn
  have h2A := two_pow_bA_le (c₀ := I.c₀) (j := I.j') hmn
  have hm : I.m ≤ coinK I.c₀ I.n I.j' := by unfold coinK; omega
  have hj : I.j' ≤ coinK I.c₀ I.n I.j' := by unfold coinK; omega
  have eP : I.P = bP I.c₀ I.m (cbP I.m I.j') := rfl
  have eT : I.T = coinT I.c₀ I.E I.n I.j' := rfl
  unfold preS
  show parseS (L I) I.n + (240 + (parS I.c₀ I.m I.j' + betaS I.P I.m (L I) I.T)) ≤ _
  unfold parS betaS
  rw [eP] at *
  have h2 : 2 ^ (bA I.c₀ I.m + 1) ≤ 2 * (2 * coinK I.c₀ I.n I.j' + 1) := by rw [pow_succ]; omega
  have hNb : (bP I.c₀ I.m (cbP I.m I.j')).N ≤ 324 * coinK I.c₀ I.n I.j' := hN
  gcongr <;> first | omega | (show bQ I.c₀ I.m (cbP I.m I.j') ≤ _; omega)

theorem poly_wtsS : PolyI ℓ₀ r₀ (fun I => wtsS I.m I.P.N (L I)) := by
  have hK := poly_K0 (ℓ₀ := ℓ₀) (r₀ := r₀)
  have h : PolyI ℓ₀ r₀ (fun I => 20 + coinK I.c₀ I.n I.j' * (452 + 24 * L I +
      324 * coinK I.c₀ I.n I.j' * 412) + (340 + 324 * coinK I.c₀ I.n I.j' * 412)) := by polyI
  refine h.mono fun _ _ _ _ I hI => ?_
  have hmn := hI.2.2.2.2.2.hmn
  have hN := bN_le (c₀ := I.c₀) (j := I.j') hmn
  have hm : I.m ≤ coinK I.c₀ I.n I.j' := by unfold coinK; omega
  have hNb : I.P.N ≤ 324 * coinK I.c₀ I.n I.j' := hN
  unfold wtsS; gcongr

theorem poly_mid : PolyI ℓ₀ r₀ (fun I => (280 + I.Pp * 92) + (alS I.m (L I) + (niS I.m (L I) +
    (80 + (20 + I.m * (bstepS I.m I.m (L I) + 12)))))) := by
  have hm := poly_m (ℓ₀ := ℓ₀) (r₀ := r₀)
  have hP := poly_Pp (ℓ₀ := ℓ₀) (r₀ := r₀)
  have h : PolyI ℓ₀ r₀ (fun I => (280 + I.Pp * 92) + ((20 + I.m * (20 + I.m * (840 + 24 * L I + 160 +
      12 * L I + 12) + 12)) + ((20 + I.m * (20 + I.m * ((80 + (30 + ((100 + I.m * (740 + 12 * L I + 92)) +
      (420 + 12 * L I))) + 160) + 160 + 12 * L I + 12) + 12)) + (80 + (20 + I.m * (((20 + I.m * (100 + I.m *
      (600 + 24 * L I + 92) + 160 + 12 * L I + 12)) + ((20 + I.m * (100 + I.m * (600 + 24 * L I + 92) + 160 +
      12 * L I + 12)) + (100 + I.m * (540 + 24 * L I + 92) + (420 + 12 * L I + (20 + I.m * (20 + I.m * (1180 +
      36 * L I + 160 + 12 * L I + 12) + 12) + (20 + I.m * (420 + 12 * L I + 160 + 12 * L I + 12) + (20 + I.m *
      (420 + 12 * L I + 160 + 12 * L I + 12) + (480 + 12 * L I + (20 + (I.m + 1) * (20 + (I.m + 1) * (360 +
      12 * L I + 160 + 12 * L I + 12) + 12)))))))))) + 12)))))) := by polyI
  refine h.mono fun _ _ _ _ I _ => ?_
  unfold alS niS niBS bstepS bdUS
  gcongr
  exact max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)


theorem poly_tail : PolyI ℓ₀ r₀ (fun I => (momPreS I.ℓ₀ I.r₀ I.Kf (L I) +
    momLS I.ℓ₀ I.r₀ I.m I.Kf (L I)) + (cumS I.ℓ₀ I.r₀ I.Kf (L I) + (((p0E I.c₁ I.p₀).cb I.Kf (L I) + 80) +
    (expoS I.NE I.DE I.P0 I.Kf (L I) + (piS I.Kf (L I) + (mtS I.Kf (L I) + ((bcE.cb I.Kf (L I) + 80) +
    finS I.Bc I.Kf (L I)))))))) := by
  have a1 := poly_cbK hL hL1 powEnt
  have a2 := poly_cbK hL hL1 (tpEnt ℓ₀)
  have a3 := poly_cbK hL hL1 (bpcEnt ℓ₀)
  have a4 := poly_cbK hL hL1 (qg 17 (qv 56))
  have a5 := poly_cbK hL hL1 (cvEnt ℓ₀ r₀)
  have a6 := poly_cbK hL hL1 (hEnt (r₀ * ℓ₀))
  have a7 := poly_cbK hL hL1 (termE ℓ₀)
  have a8 := poly_cbK hL hL1 (qc ((r₀ + 1 : ℕ) : ℤ))
  have a9 := poly_cbK hL hL1 kapEnt
  have a10 := poly_cbK hL hL1 (numEE ℓ₀ r₀)
  have a11 := poly_cbK hL hL1 (denEE ℓ₀ r₀)
  have a12 := poly_cbP hL hL1
  have a13 := poly_cbK hL hL1 neE
  have a14 := poly_cbK hL hL1 p2E
  have a15 := poly_cbK hL hL1 zE
  have a16 := poly_cbK hL hL1 enE
  have a17 := poly_cbK hL hL1 edE
  have a18 := poly_cbK hL hL1 pnE
  have a19 := poly_cbK hL hL1 pdE
  have a20 := poly_cbK hL hL1 vnE
  have a21 := poly_cbK hL hL1 vdE
  have a22 := poly_cbK hL hL1 mnE
  have a23 := poly_cbK hL hL1 mdE
  have a24 := poly_cbK hL hL1 bcE
  have a25 := poly_cbK hL hL1 sE
  have a26 := poly_cbK hL hL1 sq0E
  have a27 := poly_cbK hL hL1 (qc 0)
  have a28 := poly_cbK hL hL1 hlfE
  have a29 := poly_cbK hL hL1 stE
  have a30 := poly_cbK hL hL1 fnE
  have a31 := poly_cbK hL hL1 fdE
  have b1 := poly_tT (ℓ₀ := ℓ₀) (r₀ := r₀)
  have b2 := poly_eNe (ℓ₀ := ℓ₀) (r₀ := r₀)
  have b3 := poly_Bc (ℓ₀ := ℓ₀) (r₀ := r₀)
  have h : PolyI ℓ₀ r₀ (fun I =>
      (6 * (80 + 80) + (20 + (r₀ * ℓ₀ + 2) * (powEnt.cb I.Kf (L I) + 160 + 12 * L I + 12)) +
        (20 + (r₀ + 1) * ((tpEnt ℓ₀).cb I.Kf (L I) + 160 + 12 * L I + 12)) +
        (20 + ℓ₀ * (ℓ₀ + 3) * ((bpcEnt ℓ₀).cb I.Kf (L I) + 160 + 12 * L I + 12)) +
      (160 + (20 + (r₀ + 1) * ((((qg 17 (qv 56)).cb I.Kf (L I) + 80) + (100 + tT I.m I.ℓ₀ ^ r₀ *
        (((20 + r₀ * ℓ₀ * (r₀ * ℓ₀) * ((cvEnt ℓ₀ r₀).cb I.Kf (L I) + 160 + 12 * L I + 12)) +
          ((20 + 2 ^ (r₀ * ℓ₀) * ((hEnt (r₀ * ℓ₀)).cb I.Kf (L I) + 160 + 12 * L I + 12)) +
            ((termE ℓ₀).cb I.Kf (L I) + 80))) + 92))) + 160 + 12 * L I + 12)))) +
      ((((qc ((r₀ + 1 : ℕ) : ℤ)).cb I.Kf (L I) + 80) + ((20 + (r₀ + 1) * (kapEnt.cb I.Kf (L I) + 160 +
        12 * L I + 12)) + (((numEE ℓ₀ r₀).cb I.Kf (L I) + 80) + ((denEE ℓ₀ r₀).cb I.Kf (L I) + 80)))) +
      (((p0E I.c₁ I.p₀).cb I.Kf (L I) + 80) +
      (((neE.cb I.Kf (L I) + 80) + ((p2E.cb I.Kf (L I) + 80) + ((zE.cb I.Kf (L I) + 80) +
        ((180 + eNe I.NE I.DE I.P0 * 412) + ((enE.cb I.Kf (L I) + 80) + (edE.cb I.Kf (L I) + 80)))))) +
      (((pnE.cb I.Kf (L I) + 80) + ((pdE.cb I.Kf (L I) + 80) + ((vnE.cb I.Kf (L I) + 80) +
        (vdE.cb I.Kf (L I) + 80)))) +
      (((mnE.cb I.Kf (L I) + 80) + (mdE.cb I.Kf (L I) + 80)) +
      ((bcE.cb I.Kf (L I) + 80) +
      ((sE.cb I.Kf (L I) + 80) + (((sq0E.cb I.Kf (L I) + 80) + (((qc 0 : Ex 96 24).cb I.Kf (L I) + 80) +
        (20 + I.Bc * ((hlfE.cb I.Kf (L I) + 80) + (stE.cb I.Kf (L I) + 80) + 12)))) +
        ((fnE.cb I.Kf (L I) + 80) + (fdE.cb I.Kf (L I) + 80))))))))))) := by polyI
  refine h.mono fun _ _ _ _ I hI => ?_
  obtain ⟨-, h1, h2, h3, h4, -⟩ := hI
  unfold momPreS momLS momSS tauS cumS expoS piS mtS finS sqS
  rw [h1, h2, h3, h4]


/-- **The `F_p` program's operation count is polynomial.** -/
theorem poly_fpS : PolyI ℓ₀ r₀ (fun I => fpS I I.Kf (L I)) :=
  ((poly_preS hL hL1).add ((poly_wtsS hL hL1).add ((poly_mid hL hL1).add (poly_tail hL hL1)))).mono
    fun _ _ _ _ I _ => by unfold fpS; omega

end Steps

end Expo

end HL

end RM

end RegularSampling
