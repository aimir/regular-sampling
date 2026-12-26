/-
  Certified numerics on the machine: the `F_p` program's bordering (layout `HS 96 24`).

  From the Laplacian `N` (array `8`, row-major, stride `m`), `bordP` computes `bord N m`: the determinant into
  `43` and the adjugate into array `9`. Step `k` computes `u = Ad N_{·k}` (array `10`), `w = N_{k·} Ad` (array `11`),
  `S = N_{k·} u` (`68`), `D' = N_{kk} D − S` (`67`), the new adjugate into array `12` and copies it back.
  Math: the leading minors are positive (`lead_det_pos`) and all values are bounded by `k! B^k` (`bord_bound`).
-/
import RegularSampling.Machine.RM.FpN

namespace RegularSampling

namespace RM

namespace HL

open Num Finset IM.CumAux

variable {O L : ℕ}

/-! ### Math -/

theorem lead_det_pos {m : ℕ} (hm : 3 ≤ m) {Q : ℕ} {a : Fin m → Fin m → ℕ} (ha : ∀ j k, 0 < a j k ∧ a j k < 2 ^ Q)
    (hsym : ∀ j k, a j k = a k j) : ∀ k ≤ m, 0 < (Border.lead (NI Q a) k).det := by
  intro k hk
  have hPD : ((Int.castRingHom ℝ).mapMatrix (Border.lead (NI Q a) m)).PosDef := by
    rw [lead_NI]
    refine slap_posDef hm _ (fun j k => by unfold wI; rw [hsym]) fun j k _ => ?_
    exact_mod_cast wI_pos ha j k
  have hsub : (Int.castRingHom ℝ).mapMatrix (Border.lead (NI Q a) k) =
      ((Int.castRingHom ℝ).mapMatrix (Border.lead (NI Q a) m)).submatrix (Fin.castLE hk) (Fin.castLE hk) := by
    ext i j; rfl
  have hpos := (hPD.submatrix (Fin.castLE_injective hk)).det_pos
  rw [← hsub, ← RingHom.map_det, Int.coe_castRingHom] at hpos
  exact_mod_cast hpos

theorem det_abs_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) {B : ℤ} (hA : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ k.factorial * B ^ k := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := B) hA
  simpa [nsmul_eq_mul] using h

theorem adj_abs_le {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) {B : ℤ} (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ B)
    (i j : Fin k) : |A.adjugate i j| ≤ k.factorial * B ^ k := by
  rw [Matrix.adjugate_apply]
  refine det_abs_le _ fun r c => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp <;> linarith
  · exact hA r c

/-- **Bounds of the bordering**: determinants and adjugates of the leading minors are at most `k! B^k`. -/
theorem bord_bound (N : ℕ → ℕ → ℤ) {B : ℤ} (hB : 1 ≤ B) (hN : ∀ j k, |N j k| ≤ B) {k : ℕ}
    (hk : ∀ k' ≤ k, (Border.lead N k').det ≠ 0) :
    |(Border.bord N k).1| ≤ k.factorial * B ^ k ∧
      ∀ i j, i < k → j < k → |(Border.bord N k).2 i j| ≤ k.factorial * B ^ k := by
  obtain ⟨hD, hAd⟩ := Border.bord_spec N k hk
  have hl : ∀ i j, |Border.lead N k i j| ≤ B := fun i j => hN _ _
  refine ⟨by rw [hD]; exact det_abs_le _ hl, fun i j hi hj => ?_⟩
  rw [hAd i j hi hj]
  exact adj_abs_le _ hB hl _ _

/-! ### The step programs (step `k` in `53`, counters `54`, `55`) -/

/-- `70 := Ad_{i j} N_{j k}` for `i = 54`, `j = 55`. -/
def uT : HS 96 24 :=
  .seq (.op 71 .mul (.v 54) (.v 0)) (.seq (.op 71 .add (.v 71) (.v 55)) (.seq (.get 72 9 (.v 71))
    (.seq (.op 73 .mul (.v 55) (.v 0)) (.seq (.op 73 .add (.v 73) (.v 53)) (.seq (.get 74 8 (.v 73))
      (.op 70 .mul (.v 72) (.v 74)))))))

/-- `u_i` into array `10`. -/
def uP : HS 96 24 := .loop 54 (.v 53) (.seq (foldL .add 0 69 55 53 70 uT) (.put 10 (.v 54) (.v 69)))

/-- `70 := N_{k i} Ad_{i j}` for `j = 54`, `i = 55`. -/
def wT : HS 96 24 :=
  .seq (.op 71 .mul (.v 53) (.v 0)) (.seq (.op 71 .add (.v 71) (.v 55)) (.seq (.get 72 8 (.v 71))
    (.seq (.op 73 .mul (.v 55) (.v 0)) (.seq (.op 73 .add (.v 73) (.v 54)) (.seq (.get 74 9 (.v 73))
      (.op 70 .mul (.v 72) (.v 74)))))))

/-- `w_j` into array `11`. -/
def wP : HS 96 24 := .loop 54 (.v 53) (.seq (foldL .add 0 69 55 53 70 wT) (.put 11 (.v 54) (.v 69)))

/-- `70 := N_{k i} u_i` for `i = 55`. -/
def sT : HS 96 24 :=
  .seq (.op 71 .mul (.v 53) (.v 0)) (.seq (.op 71 .add (.v 71) (.v 55)) (.seq (.get 72 8 (.v 71))
    (.seq (.get 74 10 (.v 55)) (.op 70 .mul (.v 72) (.v 74)))))

/-- `S = Σ_i N_{k i} u_i` into `68`. -/
def sP : HS 96 24 := foldL .add 0 68 55 53 70 sT

/-- `D' = N_{k k} D − S` into `67`. -/
def dP : HS 96 24 :=
  .seq (.op 71 .mul (.v 53) (.v 0)) (.seq (.op 71 .add (.v 71) (.v 53)) (.seq (.get 72 8 (.v 71))
    (.seq (.op 67 .mul (.v 72) (.v 43)) (.op 67 .sub (.v 67) (.v 68)))))

/-- `72 := (D' Ad_{i j} + u_i w_j) / D`, `71 := i m + j` for `i = 54`, `j = 55`. -/
def a2T : HS 96 24 :=
  .seq (.op 71 .mul (.v 54) (.v 0)) (.seq (.op 71 .add (.v 71) (.v 55)) (.seq (.get 72 9 (.v 71))
    (.seq (.op 72 .mul (.v 67) (.v 72)) (.seq (.get 73 10 (.v 54)) (.seq (.get 74 11 (.v 55))
      (.seq (.op 73 .mul (.v 73) (.v 74)) (.seq (.op 72 .add (.v 72) (.v 73)) (.op 72 .div (.v 72) (.v 43)))))))))

def a2P : HS 96 24 := .loop 54 (.v 53) (.loop 55 (.v 53) (.seq a2T (.put 12 (.v 71) (.v 72))))

/-- `72 := −u_i`, `71 := i m + k` for `i = 54`. -/
def colT : HS 96 24 :=
  .seq (.get 73 10 (.v 54)) (.seq (.op 72 .sub (.c 0) (.v 73)) (.seq (.op 71 .mul (.v 54) (.v 0))
    (.op 71 .add (.v 71) (.v 53))))

def colP : HS 96 24 := .loop 54 (.v 53) (.seq colT (.put 12 (.v 71) (.v 72)))

/-- `72 := −w_j`, `71 := k m + j` for `j = 54`. -/
def rowT : HS 96 24 :=
  .seq (.get 74 11 (.v 54)) (.seq (.op 72 .sub (.c 0) (.v 74)) (.seq (.op 71 .mul (.v 53) (.v 0))
    (.op 71 .add (.v 71) (.v 54))))

def rowP : HS 96 24 := .loop 54 (.v 53) (.seq rowT (.put 12 (.v 71) (.v 72)))

/-- `Ad'_{k k} := D`, `D := D'`, `75 := k + 1`. -/
def cornP : HS 96 24 :=
  .seq (.op 71 .mul (.v 53) (.v 0)) (.seq (.op 71 .add (.v 71) (.v 53)) (.seq (.put 12 (.v 71) (.v 43))
    (.seq (.op 43 .add (.v 67) (.c 0)) (.op 75 .add (.v 53) (.c 1)))))

/-- Copy the block `i, j ≤ k` of array `12` to array `9`. -/
def cpT : HS 96 24 := .seq (.op 71 .mul (.v 54) (.v 0)) (.seq (.op 71 .add (.v 71) (.v 55)) (.get 72 12 (.v 71)))

def cpP : HS 96 24 := .loop 54 (.v 75) (.loop 55 (.v 75) (.seq cpT (.put 9 (.v 71) (.v 72))))

/-- One bordering step. -/
def bstepP : HS 96 24 := .seq uP (.seq wP (.seq sP (.seq dP (.seq a2P (.seq colP (.seq rowP (.seq cornP cpP)))))))

/-- **The bordering**: `D := 1`; `for k < m: bstepP`. -/
def bordP : HS 96 24 := .seq (.op 43 .add (.c 1) (.c 0)) (.loop 53 (.v 0) bstepP)

/-! ### The step's values and invariant -/

section Step

variable (N : ℕ → ℕ → ℤ) (Ad : ℕ → ℕ → ℤ) (k : ℕ)

def uV (i : ℕ) : ℤ := ∑ j ∈ range k, Ad i j * N j k
def wV (j : ℕ) : ℤ := ∑ i ∈ range k, N k i * Ad i j
def sV : ℤ := ∑ i ∈ range k, N k i * uV N Ad k i
def dV (D : ℤ) : ℤ := N k k * D - sV N Ad k

end Step

/-- The state at the start of step `k`. -/
def StepIn (m k : ℕ) (N : ℕ → ℕ → ℤ) (D : ℤ) (Ad : ℕ → ℕ → ℤ) (τ : St 96 24) : Prop :=
  τ.s 0 = m ∧ τ.s 53 = k ∧ τ.s 43 = D ∧ (∀ j < m, ∀ l < m, τ.A 8 (j * m + l) = N j l) ∧
    ∀ i < k, ∀ j < k, τ.A 9 (i * m + j) = Ad i j

theorem StepIn.frame {m k : ℕ} {N : ℕ → ℕ → ℤ} {D : ℤ} {Ad : ℕ → ℕ → ℤ} {τ : St 96 24} (s : HS 96 24)
    (h0 : s.wS 0 = false) (h53 : s.wS 53 = false) (h43 : s.wS 43 = false) (h8 : s.wA 8 = false)
    (h9 : s.wA 9 = false) (h : StepIn m k N D Ad τ) : StepIn m k N D Ad (s.exec τ) := by
  obtain ⟨a0, a53, a43, a8, a9⟩ := h
  refine ⟨(exec_s_frame 0 s τ h0).trans a0, (exec_s_frame 53 s τ h53).trans a53, (exec_s_frame 43 s τ h43).trans a43,
    fun j hj l hl => ?_, fun i hi j hj => ?_⟩
  · rw [exec_A_frame 8 s τ h8]; exact a8 j hj l hl
  · rw [exec_A_frame 9 s τ h9]; exact a9 i hi j hj

theorem StepIn.setS {m k : ℕ} {N : ℕ → ℕ → ℤ} {D : ℤ} {Ad : ℕ → ℕ → ℤ} {τ : St 96 24} (x : Fin 96) (v : ℤ)
    (hx : x ∉ ({0, 53, 43} : Finset (Fin 96))) (h : StepIn m k N D Ad τ) : StepIn m k N D Ad (HL.setS τ x v) := by
  obtain ⟨a0, a53, a43, a8, a9⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
  exact ⟨by rw [setS_s_apply, if_neg (Ne.symm hx.1)]; exact a0, by rw [setS_s_apply, if_neg (Ne.symm hx.2.1)]; exact a53,
    by rw [setS_s_apply, if_neg (Ne.symm hx.2.2)]; exact a43, a8, a9⟩

theorem StepIn.setA {m k : ℕ} {N : ℕ → ℕ → ℤ} {D : ℤ} {Ad : ℕ → ℕ → ℤ} {τ : St 96 24} (A : Fin 24) (t : ℕ) (v : ℤ)
    (hA : A ≠ 8 ∧ A ≠ 9) (h : StepIn m k N D Ad τ) : StepIn m k N D Ad (HL.setA τ A t v) := by
  obtain ⟨a0, a53, a43, a8, a9⟩ := h
  exact ⟨a0, a53, a43, fun j hj l hl => by rw [setA_A, if_neg (fun e => hA.1 e.1.symm)]; exact a8 j hj l hl,
    fun i hi j hj => by rw [setA_A, if_neg (fun e => hA.2 e.1.symm)]; exact a9 i hi j hj⟩

/-- The bounds of a bordering step. -/
structure BdOK (m k O L : ℕ) (N : ℕ → ℕ → ℤ) (D : ℤ) (Ad : ℕ → ℕ → ℤ) (B Bd : ℤ) : Prop where
  hk : k < m
  hB : 1 ≤ B
  hBd : 1 ≤ Bd
  hN : ∀ j l, |N j l| ≤ B
  hD : |D| ≤ Bd
  hAd : ∀ i < k, ∀ j < k, |Ad i j| ≤ Bd
  hV : 4 * (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 + 4 < O
  hL : m * m ≤ L

namespace BdOK

variable {m k O L : ℕ} {N : ℕ → ℕ → ℤ} {D : ℤ} {Ad : ℕ → ℕ → ℤ} {B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd)
include C

theorem mB : (m : ℤ) * B * Bd ≤ (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 := by
  have h1 := C.hB; have h2 := C.hBd
  have hm : (1 : ℤ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := C.hk; omega)
  have : (m : ℤ) * B * Bd ≤ ((m : ℤ) * B * Bd) * ((m : ℤ) * B * Bd) :=
    le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hm h1) h2)
  nlinarith

theorem mm_le : (m : ℤ) * m ≤ 4 * (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 := by
  have hBB : (1 : ℤ) ≤ B ^ 2 * Bd ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ C.hB) (one_le_pow₀ C.hBd)
  have h0 : (0 : ℤ) ≤ (m : ℤ) ^ 2 := by positivity
  calc (m : ℤ) * m = (m : ℤ) ^ 2 * 1 := by ring
    _ ≤ (m : ℤ) ^ 2 * (B ^ 2 * Bd ^ 2) := mul_le_mul_of_nonneg_left hBB h0
    _ ≤ 4 * ((m : ℤ) ^ 2 * (B ^ 2 * Bd ^ 2)) := le_mul_of_one_le_left (by positivity) (by norm_num)
    _ = 4 * (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 := by ring

theorem idx_lt {i j : ℕ} (hi : i < m) (hj : j < m) : i * m + j < m * m ∧ (i * m + j : ℤ) < O ∧ i * m + j < L := by
  have h1 : i * m + j < m * m := by nlinarith
  have h2 := C.mm_le
  have hV := C.hV
  refine ⟨h1, ?_, lt_of_lt_of_le h1 C.hL⟩
  have : ((i * m + j : ℕ) : ℤ) < ((m * m : ℕ) : ℤ) := by exact_mod_cast h1
  push_cast at this
  linarith

end BdOK

theorem toNat_lin (i m j : ℕ) : ((i : ℤ) * m + j).toNat = i * m + j := by
  rw [show (i : ℤ) * m + j = ((i * m + j : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]

theorem abs_sum_le_card {f : ℕ → ℤ} {c : ℤ} (n : ℕ) (hf : ∀ j < n, |f j| ≤ c) :
    |∑ j ∈ range n, f j| ≤ n * c := by
  calc |∑ j ∈ range n, f j| ≤ ∑ j ∈ range n, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range n, c := Finset.sum_le_sum fun j hj => hf j (Finset.mem_range.1 hj)
    _ = n * c := by simp

namespace BdOK

variable {m k O L : ℕ} {N : ℕ → ℕ → ℤ} {D : ℤ} {Ad : ℕ → ℕ → ℤ} {B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd)
include C

theorem prod_le {i j : ℕ} (hi : i < k) (hj : j < k) {l : ℕ} : |Ad i j * N j l| ≤ B * Bd ∧ |N l i * Ad i j| ≤ B * Bd := by
  have h1 := C.hAd i hi j hj
  have h2 := C.hN j l
  have h3 := C.hN l i
  rw [abs_mul, abs_mul]
  constructor <;> nlinarith [abs_nonneg (Ad i j), abs_nonneg (N j l), abs_nonneg (N l i)]

theorem mBBd_lt : (m : ℤ) * (B * Bd) < O := by
  have h := C.mB; have hV := C.hV
  have : (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 ≥ 0 := by positivity
  nlinarith

theorem part_le {i : ℕ} (hi : i < k) {f : ℕ → ℤ} (hf : ∀ j < k, |f j| ≤ B * Bd) {j : ℕ} (hj : j ≤ k) :
    |∑ j' ∈ range j, f j'| < O := by
  have h1 := abs_sum_le_card j fun j' hj' => hf j' (by omega)
  have h2 : (j : ℤ) * (B * Bd) ≤ m * (B * Bd) := mul_le_mul_of_nonneg_right (by exact_mod_cast (show j ≤ m by
    have := C.hk; omega)) (by have := C.hB; have := C.hBd; positivity)
  linarith [C.mBBd_lt]

end BdOK

theorem uT_HT (hO1 : 1 ≤ O) {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd)
    {i j : ℕ} (hi : i < k) (hj : j < k) :
    HT O L (fun τ => StepIn m k N D Ad τ ∧ τ.s 54 = i ∧ τ.s 55 = j) uT (fun τ => τ.s 70 = Ad i j * N j k)
      (600 + 24 * L) := by
  refine HT.of_wp hO1 fun σ hg ⟨⟨h0, h53, h43, h8, h9⟩, h54, h55⟩ => ⟨?_, by simp [uT]; omega⟩
  unfold uT
  hl_wp
  rw [h54, h55, h0, h53]
  have hk := C.hk
  obtain ⟨-, i1, i2⟩ := C.idx_lt (i := i) (j := j) (by omega) (by omega)
  obtain ⟨-, j1, j2⟩ := C.idx_lt (i := j) (j := k) (by omega) (by omega)
  have ij : (i : ℤ) * m ≤ i * m + j := by linarith [(Nat.cast_nonneg j : (0 : ℤ) ≤ j)]
  have jk : (j : ℤ) * m ≤ j * m + k := by linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  simp only [toNat_lin, h9 i hi j hj, h8 j (by omega) k hk]
  obtain ⟨p1, -⟩ := C.prod_le hi hj (l := k)
  have hm := C.mBBd_lt
  have hBB : B * Bd ≤ (m : ℤ) * (B * Bd) := le_mul_of_one_le_left (by have := C.hB; have := C.hBd; positivity)
    (by exact_mod_cast (show 1 ≤ m by omega))
  refine ⟨?_, ?_, by positivity, by exact_mod_cast i2, ?_, ?_, by positivity, by exact_mod_cast j2, by linarith, trivial⟩
  all_goals rw [abs_of_nonneg (by positivity)]; linarith

/-- The operation count of `u`. -/
def bdUS (k L : ℕ) : ℕ := 20 + k * (100 + k * (600 + 24 * L + 92) + 160 + 12 * L + 12)

theorem uP_HT (hO1 : 1 ≤ O) {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd) :
    HT O L (StepIn m k N D Ad) uP (fun τ => StepIn m k N D Ad τ ∧ ∀ i < k, τ.A 10 i = uV N Ad k i) (bdUS k L) := by
  have hk := C.hk
  have hm := C.mBBd_lt
  have hidx := C.idx_lt (i := 0) (j := k) (by omega) hk
  have hkO : k < O := by have := hidx.2.1; simp at this; exact_mod_cast this
  have hkL : k < L := by have := hidx.2.2; simpa using this
  refine tabI_HT hO1 54 53 69 54 10 (foldL .add 0 69 55 53 70 uT) k _ (fun i => uV N Ad k i) id
    (StepIn m k N D Ad) (by decide) (fun τ h => h.2.1) hkO (fun i hi => ⟨by simp; omega, by simp; omega⟩)
    (fun i _ j _ h => h) (fun i hi => C.part_le hi (fun j hj => (C.prod_le hi hj).1) le_rfl) (by decide) (by decide)
    (fun τ v h => h.setS 54 v (by decide)) (fun τ i v _ h => h.setA 10 i v (by decide)) (fun i hi => ?_)
  have hf := foldL_HT hO1 .add (by decide) 0 69 55 53 70 uT k (600 + 24 * L) (fun j => Ad i j * N j k)
    (fun j => ∑ j' ∈ range j, Ad i j' * N j' k) (fun τ => StepIn m k N D Ad τ ∧ τ.s 54 = i)
    (by decide) (by decide) (by decide) (by decide) (fun τ h => h.1.2.1) hkO (by simp; omega) (by simp)
    (fun j _ => by simp [Op.f, Finset.sum_range_succ])
    (fun j hj => C.part_le hi (fun j' hj' => (C.prod_le hi hj').1) hj) (by decide) (by decide)
    (fun τ v h => ⟨h.1.setS 55 v (by decide), by rw [setS_s_apply, if_neg (by decide)]; exact h.2⟩)
    (fun τ v h => ⟨h.1.setS 69 v (by decide), by rw [setS_s_apply, if_neg (by decide)]; exact h.2⟩)
    (fun j hj => ((uT_HT hO1 C hi hj).frame (R := fun τ => StepIn m k N D Ad τ ∧ τ.s 54 = i)
      (fun σ hσ => ⟨hσ.1.frame uT (by decide) (by decide) (by decide) (by decide) (by decide),
        (exec_s_frame 54 uT σ (by decide)).trans hσ.2⟩)).conseq (fun τ h => ⟨⟨h.1.1, h.1.2, h.2⟩, h.1⟩)
      (fun τ h => ⟨h.2, h.1⟩) le_rfl)
  exact (hf.post fun τ h => ⟨h.1.1, h.2, by simp [h.1.2]⟩).weaken le_rfl

theorem BdOK.kO {m k O L : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd) : k < O ∧ k < L := by
  have hidx := C.idx_lt (i := 0) (j := k) (by have := C.hk; omega) C.hk
  exact ⟨by have := hidx.2.1; simp at this; exact_mod_cast this, by have := hidx.2.2; simpa using this⟩

theorem wT_HT (hO1 : 1 ≤ O) {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd)
    {j i : ℕ} (hj : j < k) (hi : i < k) :
    HT O L (fun τ => StepIn m k N D Ad τ ∧ τ.s 54 = j ∧ τ.s 55 = i) wT (fun τ => τ.s 70 = N k i * Ad i j)
      (600 + 24 * L) := by
  refine HT.of_wp hO1 fun σ hg ⟨⟨h0, h53, h43, h8, h9⟩, h54, h55⟩ => ⟨?_, by simp [wT]; omega⟩
  unfold wT
  hl_wp
  rw [h54, h55, h0, h53]
  have hk := C.hk
  obtain ⟨-, i1, i2⟩ := C.idx_lt (i := k) (j := i) (by omega) (by omega)
  obtain ⟨-, j1, j2⟩ := C.idx_lt (i := i) (j := j) (by omega) (by omega)
  have ij : (k : ℤ) * m ≤ k * m + i := by linarith [(Nat.cast_nonneg i : (0 : ℤ) ≤ i)]
  have jk : (i : ℤ) * m ≤ i * m + j := by linarith [(Nat.cast_nonneg j : (0 : ℤ) ≤ j)]
  simp only [toNat_lin, h9 i hi j hj, h8 k hk i (by omega)]
  obtain ⟨-, p1⟩ := C.prod_le hi hj (l := k)
  have hm := C.mBBd_lt
  have hBB : B * Bd ≤ (m : ℤ) * (B * Bd) := le_mul_of_one_le_left (by have := C.hB; have := C.hBd; positivity)
    (by exact_mod_cast (show 1 ≤ m by omega))
  refine ⟨?_, ?_, by positivity, by exact_mod_cast i2, ?_, ?_, by positivity, by exact_mod_cast j2, by linarith,
    trivial⟩
  all_goals rw [abs_of_nonneg (by positivity)]; linarith

/-- The `u` values in array `10`. -/
def bdUIn (k : ℕ) (N Ad : ℕ → ℕ → ℤ) (τ : St 96 24) : Prop := ∀ i < k, τ.A 10 i = uV N Ad k i

theorem wP_HT (hO1 : 1 ≤ O) {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd) :
    HT O L (fun τ => StepIn m k N D Ad τ ∧ bdUIn k N Ad τ) wP
      (fun τ => (StepIn m k N D Ad τ ∧ bdUIn k N Ad τ) ∧ ∀ j < k, τ.A 11 j = wV N Ad k j) (bdUS k L) := by
  obtain ⟨hkO, hkL⟩ := C.kO
  refine tabI_HT hO1 54 53 69 54 11 (foldL .add 0 69 55 53 70 wT) k _ (fun j => wV N Ad k j) id
    (fun τ => StepIn m k N D Ad τ ∧ bdUIn k N Ad τ) (by decide) (fun τ h => h.1.2.1) hkO
    (fun i hi => ⟨by simp; omega, by simp; omega⟩)
    (fun i _ j _ h => h) (fun j hj => C.part_le hj (fun i hi => (C.prod_le hi hj).2) le_rfl) (by decide) (by decide)
    (fun τ v h => ⟨h.1.setS 54 v (by decide), h.2⟩)
    (fun τ i v _ h => ⟨h.1.setA 11 i v (by decide), fun i' hi' => by
      rw [setA_A, if_neg (fun e => absurd e.1 (by decide))]; exact h.2 i' hi'⟩)
    (fun j hj => ?_)
  have hf := foldL_HT hO1 .add (by decide) 0 69 55 53 70 wT k (600 + 24 * L) (fun i => N k i * Ad i j)
    (fun i => ∑ i' ∈ range i, N k i' * Ad i' j) (fun τ => (StepIn m k N D Ad τ ∧ bdUIn k N Ad τ) ∧ τ.s 54 = j)
    (by decide) (by decide) (by decide) (by decide) (fun τ h => h.1.1.2.1) hkO (by simp; omega) (by simp)
    (fun i _ => by simp [Op.f, Finset.sum_range_succ])
    (fun i hi => C.part_le hj (fun i' hi' => (C.prod_le hi' hj).2) hi) (by decide) (by decide)
    (fun τ v h => ⟨⟨h.1.1.setS 55 v (by decide), h.1.2⟩, by rw [setS_s_apply, if_neg (by decide)]; exact h.2⟩)
    (fun τ v h => ⟨⟨h.1.1.setS 69 v (by decide), h.1.2⟩, by rw [setS_s_apply, if_neg (by decide)]; exact h.2⟩)
    (fun i hi => ((wT_HT hO1 C hj hi).frame (R := fun τ => (StepIn m k N D Ad τ ∧ bdUIn k N Ad τ) ∧ τ.s 54 = j)
      (fun σ hσ => ⟨⟨hσ.1.1.frame wT (by decide) (by decide) (by decide) (by decide) (by decide), fun i' hi' => by
        rw [exec_A_frame 10 wT σ (by decide)]; exact hσ.1.2 i' hi'⟩,
        (exec_s_frame 54 wT σ (by decide)).trans hσ.2⟩)).conseq (fun τ h => ⟨⟨h.1.1.1, h.1.2, h.2⟩, h.1⟩)
      (fun τ h => ⟨h.2, h.1⟩) le_rfl)
  exact (hf.post fun τ h => ⟨h.1.1, h.2, by simp [h.1.2]⟩).weaken le_rfl

/-- `70 := N_{k i} u_i`. -/
theorem sT_HT (hO1 : 1 ≤ O) {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd)
    {i : ℕ} (hi : i < k) (hu : |uV N Ad k i| ≤ m * (B * Bd)) (hB2 : (m : ℤ) * B * (m * (B * Bd)) < O) :
    HT O L (fun τ => (StepIn m k N D Ad τ ∧ bdUIn k N Ad τ) ∧ τ.s 55 = i) sT
      (fun τ => τ.s 70 = N k i * uV N Ad k i) (540 + 24 * L) := by
  refine HT.of_wp hO1 fun σ hg ⟨⟨⟨h0, h53, h43, h8, h9⟩, hU⟩, h55⟩ => ⟨?_, by simp [sT]; omega⟩
  unfold sT
  hl_wp
  rw [h55, h0, h53]
  have hk := C.hk
  obtain ⟨-, i1, i2⟩ := C.idx_lt (i := k) (j := i) (by omega) (by omega)
  have ij : (k : ℤ) * m ≤ k * m + i := by linarith [(Nat.cast_nonneg i : (0 : ℤ) ≤ i)]
  have hiL : (i : ℤ) < L := by have := C.kO.2; exact_mod_cast (show i < L by omega)
  simp only [toNat_lin, Int.toNat_natCast, h8 k hk i (by omega), hU i hi]
  have hp : |N k i * uV N Ad k i| ≤ B * (m * (B * Bd)) := by
    rw [abs_mul]; exact mul_le_mul (C.hN k i) hu (abs_nonneg _) (by have := C.hB; positivity)
  have hm1 : B * (m * (B * Bd)) ≤ m * B * (m * (B * Bd)) := by
    have : (1 : ℤ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have : 0 ≤ B * (m * (B * Bd)) := by have := C.hB; have := C.hBd; positivity
    nlinarith
  refine ⟨?_, ?_, by positivity, by exact_mod_cast i2, by positivity, hiL, by linarith, trivial⟩
  all_goals rw [abs_of_nonneg (by positivity)]; linarith

/-- The `w` values in array `11`. -/
def WIn (k : ℕ) (N Ad : ℕ → ℕ → ℤ) (τ : St 96 24) : Prop := ∀ j < k, τ.A 11 j = wV N Ad k j

namespace BdOK

variable {m k O L : ℕ} {N : ℕ → ℕ → ℤ} {D : ℤ} {Ad : ℕ → ℕ → ℤ} {B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd)
include C

theorem u_le (i : ℕ) (hi : i < k) : |uV N Ad k i| ≤ m * (B * Bd) := by
  have h := abs_sum_le_card k fun j hj => (C.prod_le hi hj (l := k)).1
  have : (k : ℤ) * (B * Bd) ≤ m * (B * Bd) := mul_le_mul_of_nonneg_right (by exact_mod_cast C.hk.le)
    (by have := C.hB; have := C.hBd; positivity)
  unfold uV; linarith

theorem w_le (j : ℕ) (hj : j < k) : |wV N Ad k j| ≤ m * (B * Bd) := by
  have h := abs_sum_le_card k fun i hi => (C.prod_le hi hj (l := k)).2
  have : (k : ℤ) * (B * Bd) ≤ m * (B * Bd) := mul_le_mul_of_nonneg_right (by exact_mod_cast C.hk.le)
    (by have := C.hB; have := C.hBd; positivity)
  unfold wV; linarith

theorem bd0 : (0 : ℤ) ≤ (m : ℤ) ^ 2 * B ^ 2 * Bd := by have := C.hB; have := C.hBd; positivity

theorem big : (m : ℤ) * B * (m * (B * Bd)) ≤ (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 :=
  calc (m : ℤ) * B * (m * (B * Bd)) = ((m : ℤ) ^ 2 * B ^ 2 * Bd) * 1 := by ring
    _ ≤ ((m : ℤ) ^ 2 * B ^ 2 * Bd) * Bd := mul_le_mul_of_nonneg_left C.hBd C.bd0
    _ = (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 := by ring

theorem big_lt : (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 < O := by
  have h1 := C.hV
  have h2 : (0 : ℤ) ≤ (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 := by have := C.hB; have := C.hBd; positivity
  linarith

theorem bd1 : B * Bd ≤ (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 := by
  have hm : (1 : ℤ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := C.hk; omega)
  have h1 : (1 : ℤ) ≤ (m : ℤ) ^ 2 * B * Bd := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) C.hB) C.hBd
  have h0 : (0 : ℤ) ≤ B * Bd := by have := C.hB; have := C.hBd; positivity
  calc B * Bd = (B * Bd) * 1 := by ring
    _ ≤ (B * Bd) * ((m : ℤ) ^ 2 * B * Bd) := mul_le_mul_of_nonneg_left h1 h0
    _ = (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 := by ring

theorem s_le : |sV N Ad k| ≤ (m : ℤ) * B * (m * (B * Bd)) := by
  have h := abs_sum_le_card (f := fun i => N k i * uV N Ad k i) (c := B * (m * (B * Bd))) k fun i hi => by
    rw [abs_mul]; exact mul_le_mul (C.hN k i) (C.u_le i hi) (abs_nonneg _) (by have := C.hB; positivity)
  have : (k : ℤ) * (B * (m * (B * Bd))) ≤ m * B * (m * (B * Bd)) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast C.hk.le)
      (by have := C.hB; positivity)) (by have := C.hB; have := C.hBd; positivity)
  exact le_trans h this

theorem d_le : |dV N Ad k D| ≤ 2 * ((m : ℤ) ^ 2 * B ^ 2 * Bd) := by
  have h1 : |N k k * D| ≤ B * Bd := by
    rw [abs_mul]; exact mul_le_mul (C.hN k k) C.hD (abs_nonneg _) (by have := C.hB; positivity)
  have h2 := C.s_le
  have e : (m : ℤ) * B * (m * (B * Bd)) = (m : ℤ) ^ 2 * B ^ 2 * Bd := by ring
  rw [e] at h2
  have h3 : B * Bd ≤ (m : ℤ) ^ 2 * B ^ 2 * Bd := by
    have hm : (1 : ℤ) ≤ m := by exact_mod_cast (show 1 ≤ m by have := C.hk; omega)
    have h1 : (1 : ℤ) ≤ (m : ℤ) ^ 2 * B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm) C.hB
    have h0 : (0 : ℤ) ≤ B * Bd := by have := C.hB; have := C.hBd; positivity
    calc B * Bd = 1 * (B * Bd) := by ring
      _ ≤ ((m : ℤ) ^ 2 * B) * (B * Bd) := mul_le_mul_of_nonneg_right h1 h0
      _ = (m : ℤ) ^ 2 * B ^ 2 * Bd := by ring
  unfold dV
  calc |N k k * D - sV N Ad k| ≤ |N k k * D| + |sV N Ad k| := abs_sub _ _
    _ ≤ 2 * ((m : ℤ) ^ 2 * B ^ 2 * Bd) := by linarith

end BdOK

/-- The step state with `u`, `w`. -/
def StepUW (m k : ℕ) (N : ℕ → ℕ → ℤ) (D : ℤ) (Ad : ℕ → ℕ → ℤ) (τ : St 96 24) : Prop :=
  (StepIn m k N D Ad τ ∧ bdUIn k N Ad τ) ∧ WIn k N Ad τ

theorem sP_HT (hO1 : 1 ≤ O) {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd) :
    HT O L (StepUW m k N D Ad) sP (fun τ => StepUW m k N D Ad τ ∧ τ.s 68 = sV N Ad k) (100 + k * (540 + 24 * L + 92)) := by
  obtain ⟨hkO, hkL⟩ := C.kO
  have hb := C.big
  have hbl := C.big_lt
  refine foldL_HT hO1 .add (by decide) 0 68 55 53 70 sT k (540 + 24 * L) (fun i => N k i * uV N Ad k i)
    (fun i => ∑ i' ∈ range i, N k i' * uV N Ad k i') (StepUW m k N D Ad)
    (by decide) (by decide) (by decide) (by decide) (fun τ h => h.1.1.2.1) hkO (by simp; omega) (by simp)
    (fun i _ => by simp [Op.f, Finset.sum_range_succ]) (fun i hi => ?_) (by decide) (by decide)
    (fun τ v h => ⟨⟨h.1.1.setS 55 v (by decide), h.1.2⟩, h.2⟩)
    (fun τ v h => ⟨⟨h.1.1.setS 68 v (by decide), h.1.2⟩, h.2⟩) (fun i hi => ?_)
  · have h := abs_sum_le_card (f := fun i => N k i * uV N Ad k i) (c := B * (m * (B * Bd))) i fun i' hi' => by
      rw [abs_mul]; exact mul_le_mul (C.hN k i') (C.u_le i' (by omega)) (abs_nonneg _) (by have := C.hB; positivity)
    have : (i : ℤ) * (B * (m * (B * Bd))) ≤ m * B * (m * (B * Bd)) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast
        (show i ≤ m by have := C.hk; omega)) (by have := C.hB; positivity)) (by have := C.hB; have := C.hBd; positivity)
    exact lt_of_le_of_lt (le_trans h this) (lt_of_le_of_lt hb hbl)
  · refine ((sT_HT hO1 C hi (C.u_le i hi) (lt_of_le_of_lt hb hbl)).frame (R := StepUW m k N D Ad) (fun σ hσ =>
      ⟨⟨hσ.1.1.frame sT (by decide) (by decide) (by decide) (by decide) (by decide), fun i' hi' => by
        rw [exec_A_frame 10 sT σ (by decide)]; exact hσ.1.2 i' hi'⟩, fun j' hj' => by
        rw [exec_A_frame 11 sT σ (by decide)]; exact hσ.2 j' hj'⟩)).conseq (fun τ h => ⟨⟨h.1.1, h.2⟩, h.1⟩)
      (fun τ h => ⟨h.2, h.1⟩) le_rfl

theorem dP_HT (hO1 : 1 ≤ O) {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd) :
    HT O L (fun τ => StepUW m k N D Ad τ ∧ τ.s 68 = sV N Ad k) dP
      (fun τ => StepUW m k N D Ad τ ∧ τ.s 67 = dV N Ad k D) (420 + 12 * L) := by
  refine HT.of_wp hO1 fun σ hg ⟨⟨⟨⟨h0, h53, h43, h8, h9⟩, hU⟩, hW⟩, h68⟩ => ⟨?_, by simp [dP]; omega⟩
  unfold dP StepUW StepIn bdUIn WIn
  hl_wp
  rw [h0, h53, h43, h68]
  have hk := C.hk
  obtain ⟨-, i1, i2⟩ := C.idx_lt (i := k) (j := k) hk hk
  have ij : (k : ℤ) * m ≤ k * m + k := by linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  simp only [toNat_lin, h8 k hk k hk]
  have h1 : |N k k * D| ≤ B * Bd := by
    rw [abs_mul]; exact mul_le_mul (C.hN k k) C.hD (abs_nonneg _) (by have := C.hB; positivity)
  have hd := C.d_le
  have hb := C.big_lt
  have hB2 := C.bd1
  have hB3 : 2 * ((m : ℤ) ^ 2 * B ^ 2 * Bd) ≤ 2 * ((m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2) := by
    have := C.big; have e : (m : ℤ) * B * (m * (B * Bd)) = (m : ℤ) ^ 2 * B ^ 2 * Bd := by ring
    linarith
  have hV := C.hV
  refine ⟨?_, ?_, by positivity, by exact_mod_cast i2, by linarith, ?_, ⟨⟨⟨⟨trivial, trivial, trivial, h8, h9⟩, hU⟩, hW⟩,
    rfl⟩⟩
  · rw [abs_of_nonneg (by positivity)]; linarith
  · rw [abs_of_nonneg (by positivity)]; linarith
  · have e : N k k * D - sV N Ad k = dV N Ad k D := rfl
    rw [e]; linarith

/-- The new inner entries. -/
def a2V (N Ad : ℕ → ℕ → ℤ) (k : ℕ) (D : ℤ) (i j : ℕ) : ℤ :=
  (dV N Ad k D * Ad i j + uV N Ad k i * wV N Ad k j) / D

theorem StepUW.frame {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D : ℤ} {τ : St 96 24} (s : HS 96 24)
    (h0 : s.wS 0 = false) (h53 : s.wS 53 = false) (h43 : s.wS 43 = false) (h8 : s.wA 8 = false)
    (h9 : s.wA 9 = false) (h10 : s.wA 10 = false) (h11 : s.wA 11 = false) (h : StepUW m k N D Ad τ) :
    StepUW m k N D Ad (s.exec τ) :=
  ⟨⟨h.1.1.frame s h0 h53 h43 h8 h9, fun i hi => by rw [exec_A_frame 10 s τ h10]; exact h.1.2 i hi⟩,
    fun j hj => by rw [exec_A_frame 11 s τ h11]; exact h.2 j hj⟩

theorem StepUW.setS {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D : ℤ} {τ : St 96 24} (x : Fin 96) (v : ℤ)
    (hx : x ∉ ({0, 53, 43} : Finset (Fin 96))) (h : StepUW m k N D Ad τ) : StepUW m k N D Ad (HL.setS τ x v) :=
  ⟨⟨h.1.1.setS x v hx, h.1.2⟩, h.2⟩

theorem StepUW.setA {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D : ℤ} {τ : St 96 24} (A : Fin 24) (t : ℕ) (v : ℤ)
    (hA : A ≠ 8 ∧ A ≠ 9 ∧ A ≠ 10 ∧ A ≠ 11) (h : StepUW m k N D Ad τ) : StepUW m k N D Ad (HL.setA τ A t v) :=
  ⟨⟨h.1.1.setA A t v ⟨hA.1, hA.2.1⟩, fun i hi => by rw [setA_A, if_neg (fun e => hA.2.2.1 e.1.symm)]; exact h.1.2 i hi⟩,
    fun j hj => by rw [setA_A, if_neg (fun e => hA.2.2.2 e.1.symm)]; exact h.2 j hj⟩

theorem a2V_le {m k O L : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd) {i j : ℕ}
    (hi : i < k) (hj : j < k) :
    |dV N Ad k D * Ad i j| ≤ 2 * ((m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2) ∧
      |uV N Ad k i * wV N Ad k j| ≤ (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 := by
  have hd := C.d_le
  have ha := C.hAd i hi j hj
  have hu := C.u_le i hi
  have hw := C.w_le j hj
  have h0 := C.bd0
  constructor
  · rw [abs_mul]
    calc |dV N Ad k D| * |Ad i j| ≤ (2 * ((m : ℤ) ^ 2 * B ^ 2 * Bd)) * Bd :=
          mul_le_mul hd ha (abs_nonneg _) (by positivity)
      _ = 2 * ((m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2) := by ring
  · rw [abs_mul]
    calc |uV N Ad k i| * |wV N Ad k j| ≤ (m * (B * Bd)) * (m * (B * Bd)) :=
          mul_le_mul hu hw (abs_nonneg _) (by have := C.hB; have := C.hBd; positivity)
      _ = (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 := by ring

theorem a2T_HT (hO1 : 1 ≤ O) {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd)
    (hDp : 0 < D) {i j : ℕ} (hi : i < k) (hj : j < k) :
    HT O L (fun τ => (StepUW m k N D Ad τ ∧ τ.s 67 = dV N Ad k D) ∧ τ.s 54 = i ∧ τ.s 55 = j) a2T
      (fun τ => (StepUW m k N D Ad τ ∧ τ.s 67 = dV N Ad k D) ∧ τ.s 54 = i ∧ τ.s 72 = a2V N Ad k D i j ∧
        τ.s 71 = i * m + j) (1180 + 36 * L) := by
  refine HT.of_wp hO1 fun σ hg ⟨⟨⟨⟨⟨h0, h53, h43, h8, h9⟩, hU⟩, hW⟩, h67⟩, h54, h55⟩ => ⟨?_, by simp [a2T]; omega⟩
  unfold a2T StepUW StepIn bdUIn WIn
  hl_wp
  rw [h54, h55, h0, h67, h43]
  have hk := C.hk
  simp only [toNat_lin, Int.toNat_natCast, h9 i hi j hj, hU i hi, hW j hj]
  obtain ⟨-, i1, i2⟩ := C.idx_lt (i := i) (j := j) (by omega) (by omega)
  have ij : (i : ℤ) * m ≤ i * m + j := by linarith [(Nat.cast_nonneg j : (0 : ℤ) ≤ j)]
  obtain ⟨p1, p2⟩ := a2V_le C hi hj
  have hV := C.hV
  have h0' := C.bd0
  have hsum : |dV N Ad k D * Ad i j + uV N Ad k i * wV N Ad k j| ≤ 3 * ((m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2) :=
    le_trans (abs_add_le _ _) (by linarith)
  have hq := Int.abs_ediv_le_abs (dV N Ad k D * Ad i j + uV N Ad k i * wV N Ad k j) D
  have hpos : (0 : ℤ) ≤ (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 := by have := C.hB; have := C.hBd; positivity
  have hiL : (i : ℤ) < L ∧ (j : ℤ) < L := by
    have := C.kO.2; exact ⟨by exact_mod_cast (show i < L by omega), by exact_mod_cast (show j < L by omega)⟩
  refine ⟨?_, ?_, by positivity, by exact_mod_cast i2, by linarith, by positivity, hiL.1, by positivity, hiL.2,
    by linarith, by linarith, by linarith, hDp, ?_⟩
  · rw [abs_of_nonneg (by positivity)]; linarith
  · rw [abs_of_nonneg (by positivity)]; linarith
  · refine ⟨⟨⟨⟨⟨?_, ?_, ?_, h8, h9⟩, hU⟩, hW⟩, ?_⟩, ?_, ?_, ?_⟩ <;> first | trivial | rfl | simp [a2V]

/-- The new inner entries in array `12`. -/
def A2In (m k : ℕ) (N Ad : ℕ → ℕ → ℤ) (D : ℤ) (τ : St 96 24) : Prop :=
  ∀ i < k, ∀ j < k, τ.A 12 (i * m + j) = a2V N Ad k D i j

theorem a2P_HT (hO1 : 1 ≤ O) {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd)
    (hDp : 0 < D) :
    HT O L (fun τ => StepUW m k N D Ad τ ∧ τ.s 67 = dV N Ad k D) a2P
      (fun τ => (StepUW m k N D Ad τ ∧ τ.s 67 = dV N Ad k D) ∧ A2In m k N Ad D τ)
      (20 + k * (20 + k * (1180 + 36 * L + 160 + 12 * L + 12) + 12)) := by
  obtain ⟨hkO, hkL⟩ := C.kO
  have hk := C.hk
  have hkm : k * m < m * m := Nat.mul_lt_mul_of_pos_right hk (by omega)
  have hmm := C.idx_lt (i := 0) (j := 0) (by omega) (by omega)
  have hmmO : m * m < O := by
    have := C.mm_le; have := C.hV
    have h : ((m * m : ℕ) : ℤ) < O := by push_cast; linarith
    exact_mod_cast h
  refine tab2s_HT hO1 54 55 53 53 72 71 12 a2T k k m _ hk.le (fun i j => a2V N Ad k D i j)
    (fun τ => StepUW m k N D Ad τ ∧ τ.s 67 = dV N Ad k D) (by decide) (by decide) (by decide)
    (fun τ h => h.1.1.1.2.1) (fun τ h => h.1.1.1.2.1) hkO hkO (le_trans hkm.le C.hL) (lt_trans hkm hmmO)
    (fun i hi j hj => by
      obtain ⟨p1, p2⟩ := a2V_le C hi hj
      have hsum : |dV N Ad k D * Ad i j + uV N Ad k i * wV N Ad k j| ≤ 3 * ((m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2) :=
        le_trans (abs_add_le _ _) (by linarith)
      have hq := Int.abs_ediv_le_abs (dV N Ad k D * Ad i j + uV N Ad k i * wV N Ad k j) D
      have hpos : (0 : ℤ) ≤ (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 := by have := C.hB; have := C.hBd; positivity
      have hV := C.hV
      unfold a2V; linarith)
    (by decide) (by decide) (by decide)
    (fun τ v h => ⟨h.1.setS 54 v (by decide), by rw [setS_s_apply, if_neg (by decide)]; exact h.2⟩)
    (fun τ v h => ⟨h.1.setS 55 v (by decide), by rw [setS_s_apply, if_neg (by decide)]; exact h.2⟩)
    (fun τ t v _ h => ⟨h.1.setA 12 t v (by decide), h.2⟩)
    (fun i hi j hj => (a2T_HT hO1 C hDp hi hj).conseq (fun τ h => h) (fun τ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩) le_rfl)

theorem BdOK.u_lt {m k O L : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd) {i : ℕ}
    (hi : i < k) : |uV N Ad k i| < O ∧ |wV N Ad k i| < O := by
  have e : (m : ℤ) * (B * Bd) = m * B * Bd := by ring
  have h1 := C.mB
  have h2 := C.big_lt
  exact ⟨lt_of_le_of_lt (le_trans (C.u_le i hi) (by rw [e]; exact h1)) h2,
    lt_of_le_of_lt (le_trans (C.w_le i hi) (by rw [e]; exact h1)) h2⟩

theorem idx_inj {m i i' j j' : ℕ} (hj : j < m) (hj' : j' < m) (h : i * m + j = i' * m + j') : i = i' ∧ j = j' := by
  have hm : 0 < m := by omega
  have h1 : (i * m + j) % m = j := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have h2 : (i' * m + j') % m = j' := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']
  have h3 : (i * m + j) / m = i := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj, zero_add]
  have h4 : (i' * m + j') / m = i' := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj', zero_add]
  exact ⟨by rw [← h3, ← h4, h], by rw [← h1, ← h2, h]⟩

/-- The step state before the borders. -/
def Step5 (m k : ℕ) (N Ad : ℕ → ℕ → ℤ) (D : ℤ) (τ : St 96 24) : Prop :=
  (StepUW m k N D Ad τ ∧ τ.s 67 = dV N Ad k D) ∧ A2In m k N Ad D τ

/-- The new column in array `12`. -/
def ColIn (m k : ℕ) (N Ad : ℕ → ℕ → ℤ) (τ : St 96 24) : Prop := ∀ i < k, τ.A 12 (i * m + k) = -uV N Ad k i

theorem colP_HT (hO1 : 1 ≤ O) {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd) :
    HT O L (Step5 m k N Ad D) colP (fun τ => Step5 m k N Ad D τ ∧ ColIn m k N Ad τ)
      (20 + k * (420 + 12 * L + 160 + 12 * L + 12)) := by
  obtain ⟨hkO, hkL⟩ := C.kO
  have hk := C.hk
  refine (tabI_HT hO1 54 53 72 71 12 colT k (420 + 12 * L) (fun i => -uV N Ad k i) (fun i => i * m + k)
    (Step5 m k N Ad D) (by decide) (fun τ h => h.1.1.1.1.2.1) hkO
    (fun i hi => ⟨(C.idx_lt (i := i) (j := k) (by omega) hk).2.2, by exact_mod_cast (C.idx_lt (i := i) (j := k)
      (by omega) hk).2.1⟩)
    (fun i _ j _ h => (idx_inj hk hk h).1)
    (fun i hi => by rw [abs_neg]; exact (C.u_lt hi).1) (by decide) (by decide)
    (fun τ v h => ⟨⟨h.1.1.setS 54 v (by decide), by rw [setS_s_apply, if_neg (by decide)]; exact h.1.2⟩, h.2⟩)
    (fun τ i v hi h => ⟨⟨h.1.1.setA 12 _ v (by decide), h.1.2⟩, fun i' hi' j' hj' => by
      rw [setA_A, if_neg (fun e => by have := (idx_inj (by omega) hk e.2).2; omega)]; exact h.2 i' hi' j' hj'⟩)
    (fun i hi => ?_)).post fun τ h => h
  refine HT.of_wp hO1 fun σ hg ⟨⟨⟨⟨⟨⟨h0, h53, h43, h8, h9⟩, hU⟩, hW⟩, h67⟩, hA2⟩, h54⟩ => ⟨?_, by simp [colT]; omega⟩
  unfold colT Step5 StepUW StepIn bdUIn WIn A2In
  hl_wp
  rw [h54, h0, h53]
  simp only [Int.toNat_natCast, hU i hi]
  have hb := (C.u_lt hi).1
  have hiL : (i : ℤ) < L := by exact_mod_cast (show i < L by omega)
  obtain ⟨-, i1, -⟩ := C.idx_lt (i := i) (j := k) (by omega) hk
  have ij : (i : ℤ) * m ≤ i * m + k := by linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  refine ⟨by positivity, hiL, by omega, by rw [zero_sub, abs_neg]; exact hb, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]; linarith
  · rw [abs_of_nonneg (by positivity)]; linarith
  · exact ⟨⟨⟨⟨⟨⟨trivial, trivial, h43, h8, h9⟩, hU⟩, hW⟩, h67⟩, hA2⟩, by ring, by push_cast; ring⟩

/-- The new row in array `12`. -/
def RowIn (m k : ℕ) (N Ad : ℕ → ℕ → ℤ) (τ : St 96 24) : Prop := ∀ j < k, τ.A 12 (k * m + j) = -wV N Ad k j

theorem rowP_HT (hO1 : 1 ≤ O) {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd) :
    HT O L (fun τ => Step5 m k N Ad D τ ∧ ColIn m k N Ad τ) rowP
      (fun τ => (Step5 m k N Ad D τ ∧ ColIn m k N Ad τ) ∧ RowIn m k N Ad τ)
      (20 + k * (420 + 12 * L + 160 + 12 * L + 12)) := by
  obtain ⟨hkO, hkL⟩ := C.kO
  have hk := C.hk
  refine (tabI_HT hO1 54 53 72 71 12 rowT k (420 + 12 * L) (fun j => -wV N Ad k j) (fun j => k * m + j)
    (fun τ => Step5 m k N Ad D τ ∧ ColIn m k N Ad τ) (by decide) (fun τ h => h.1.1.1.1.1.2.1) hkO
    (fun j hj => ⟨(C.idx_lt (i := k) (j := j) hk (by omega)).2.2, by exact_mod_cast (C.idx_lt (i := k) (j := j)
      hk (by omega)).2.1⟩)
    (fun i _ j _ h => by omega)
    (fun j hj => by rw [abs_neg]; exact (C.u_lt hj).2) (by decide) (by decide)
    (fun τ v h => ⟨⟨⟨h.1.1.1.setS 54 v (by decide), by rw [setS_s_apply, if_neg (by decide)]; exact h.1.1.2⟩, h.1.2⟩,
      h.2⟩)
    (fun τ j v hj h => ⟨⟨⟨h.1.1.1.setA 12 _ v (by decide), h.1.1.2⟩, fun i' hi' j' hj' => by
      rw [setA_A, if_neg (fun e => by have := (idx_inj (by omega) (by omega) e.2).1; omega)]; exact h.1.2 i' hi' j' hj'⟩,
      fun i' hi' => by
      rw [setA_A, if_neg (fun e => by have := (idx_inj hk (by omega) e.2).1; omega)]; exact h.2 i' hi'⟩)
    (fun j hj => ?_)).post fun τ h => ⟨h.1, h.2⟩
  refine HT.of_wp hO1 fun σ hg ⟨⟨⟨⟨⟨⟨⟨h0, h53, h43, h8, h9⟩, hU⟩, hW⟩, h67⟩, hA2⟩, hC⟩, h54⟩ =>
    ⟨?_, by simp [rowT]; omega⟩
  unfold rowT Step5 StepUW StepIn bdUIn WIn A2In ColIn
  hl_wp
  rw [h54, h0, h53]
  simp only [Int.toNat_natCast, hW j hj]
  have hb := (C.u_lt hj).2
  have hjL : (j : ℤ) < L := by exact_mod_cast (show j < L by omega)
  obtain ⟨-, i1, -⟩ := C.idx_lt (i := k) (j := j) hk (by omega)
  have ij : (k : ℤ) * m ≤ k * m + j := by linarith [(Nat.cast_nonneg j : (0 : ℤ) ≤ j)]
  refine ⟨by positivity, hjL, by omega, by rw [zero_sub, abs_neg]; exact hb, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]; linarith
  · rw [abs_of_nonneg (by positivity)]; linarith
  · exact ⟨⟨⟨⟨⟨⟨⟨trivial, trivial, h43, h8, h9⟩, hU⟩, hW⟩, h67⟩, hA2⟩, hC⟩, by ring, by push_cast; ring⟩

theorem bstep_fst (N Ad : ℕ → ℕ → ℤ) (k : ℕ) (D : ℤ) : (Border.bstep N k D Ad).1 = dV N Ad k D := rfl

theorem bstep_snd (N Ad : ℕ → ℕ → ℤ) (k : ℕ) (D : ℤ) (i j : ℕ) : (Border.bstep N k D Ad).2 i j =
    if i < k ∧ j < k then a2V N Ad k D i j else if i < k ∧ j = k then -uV N Ad k i
    else if i = k ∧ j < k then -wV N Ad k j else if i = k ∧ j = k then D else 0 := rfl

theorem blk_eq {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D : ℤ} (hk : k < m) {τ : St 96 24} (hA2 : A2In m k N Ad D τ)
    (hC : ColIn m k N Ad τ) (hR : RowIn m k N Ad τ) {i j : ℕ} (hi : i < k + 1) (hj : j < k + 1) :
    (setA τ 12 (k * m + k) D).A 12 (i * m + j) = (Border.bstep N k D Ad).2 i j := by
  rw [setA_A, bstep_snd]
  by_cases hik : i = k
  · subst hik
    by_cases hjk : j = i
    · subst hjk; simp
    · rw [if_neg (fun e => hjk (idx_inj (by omega) hk e.2).2), if_neg (by omega), if_neg (by omega),
        if_pos ⟨rfl, by omega⟩]
      exact hR j (by omega)
  · rw [if_neg (fun e => hik (idx_inj (by omega) hk e.2).1)]
    by_cases hjk : j = k
    · subst hjk; rw [if_neg (by omega), if_pos ⟨by omega, rfl⟩]; exact hC i (by omega)
    · rw [if_pos ⟨by omega, by omega⟩]; exact hA2 i (by omega) j (by omega)

/-- The state after a step's new adjugate block. -/
def NewIn (m k : ℕ) (N : ℕ → ℕ → ℤ) (D : ℤ) (Ad : ℕ → ℕ → ℤ) (τ : St 96 24) : Prop :=
  τ.s 0 = m ∧ τ.s 53 = k ∧ τ.s 43 = (Border.bstep N k D Ad).1 ∧ (∀ j < m, ∀ l < m, τ.A 8 (j * m + l) = N j l) ∧
    τ.s 75 = k + 1 ∧ ∀ i < k + 1, ∀ j < k + 1, τ.A 12 (i * m + j) = (Border.bstep N k D Ad).2 i j

theorem cornP_HT (hO1 : 1 ≤ O) {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd) :
    HT O L (fun τ => (Step5 m k N Ad D τ ∧ ColIn m k N Ad τ) ∧ RowIn m k N Ad τ) cornP (NewIn m k N D Ad)
      (480 + 12 * L) := by
  refine HT.of_wp hO1 fun σ hg ⟨⟨⟨⟨⟨⟨⟨h0, h53, h43, h8, h9⟩, hU⟩, hW⟩, h67⟩, hA2⟩, hC⟩, hR⟩ =>
    ⟨?_, by simp [cornP]; omega⟩
  have hk := C.hk
  have hblk := fun i j (hi : i < k + 1) (hj : j < k + 1) => blk_eq (D := D) hk hA2 hC hR hi hj
  unfold cornP NewIn
  hl_wp
  rw [h0, h53, h43, h67]
  obtain ⟨-, i1, i2⟩ := C.idx_lt (i := k) (j := k) hk hk
  have ij : (k : ℤ) * m ≤ k * m + k := by linarith [(Nat.cast_nonneg k : (0 : ℤ) ≤ k)]
  have hd := C.d_le
  have hb := C.big_lt
  have hB3 : 2 * ((m : ℤ) ^ 2 * B ^ 2 * Bd) ≤ 2 * ((m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2) := by
    have := C.big; have e : (m : ℤ) * B * (m * (B * Bd)) = (m : ℤ) ^ 2 * B ^ 2 * Bd := by ring
    linarith
  have hV := C.hV
  have hkO := C.kO.1
  simp only [toNat_lin]
  have hO4 : (4 : ℤ) < O := by
    have : (0 : ℤ) ≤ 4 * (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 := by have := C.hB; have := C.hBd; positivity
    linarith
  have hk1 : |(k : ℤ) + 1| < O := by
    have h1 := C.mm_le
    have h2 : (m : ℤ) ≤ m * m := by
      have : (1 : ℤ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith
    have h3 : (k : ℤ) + 1 ≤ m := by exact_mod_cast hk
    rw [abs_of_nonneg (by positivity)]; linarith
  refine ⟨?_, ?_, by positivity, by exact_mod_cast i2, by linarith, by linarith, by linarith, hk1, trivial, trivial,
    rfl, fun j hj l hl => by first | exact h8 j hj l hl | (simp only [false_and, if_false]; exact h8 j hj l hl),
    trivial, fun i hi j hj => ?_⟩
  · rw [abs_of_nonneg (by positivity)]; linarith
  · rw [abs_of_nonneg (by positivity)]; linarith
  · have := hblk i j hi hj
    simpa [setA_A] using this

theorem bstep_snd_lt {m k O L : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd) (i j : ℕ) :
    |(Border.bstep N k D Ad).2 i j| < O := by
  have hV := C.hV
  have h0 : (0 : ℤ) ≤ (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 := by have := C.hB; have := C.hBd; positivity
  rw [bstep_snd]
  split_ifs with h1 h2 h3 h4
  · obtain ⟨p1, p2⟩ := a2V_le C h1.1 h1.2
    have hsum : |dV N Ad k D * Ad i j + uV N Ad k i * wV N Ad k j| ≤ 3 * ((m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2) :=
      le_trans (abs_add_le _ _) (by linarith)
    have hq := Int.abs_ediv_le_abs (dV N Ad k D * Ad i j + uV N Ad k i * wV N Ad k j) D
    unfold a2V; linarith
  · rw [abs_neg]; exact (C.u_lt h2.1).1
  · rw [abs_neg]; exact (C.u_lt h3.2).2
  · have := C.hD; have := C.bd1; linarith [le_mul_of_one_le_left (by linarith [C.hBd] : (0 : ℤ) ≤ Bd) C.hB]
  · simp; linarith

theorem cpP_HT (hO1 : 1 ≤ O) {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd) :
    HT O L (NewIn m k N D Ad) cpP
      (fun τ => NewIn m k N D Ad τ ∧ ∀ i < k + 1, ∀ j < k + 1, τ.A 9 (i * m + j) = (Border.bstep N k D Ad).2 i j)
      (20 + (k + 1) * (20 + (k + 1) * (360 + 12 * L + 160 + 12 * L + 12) + 12)) := by
  have hk := C.hk
  have hmm := C.mm_le
  have hV := C.hV
  have h0 : (0 : ℤ) ≤ 4 * (m : ℤ) ^ 2 * B ^ 2 * Bd ^ 2 := by have := C.hB; have := C.hBd; positivity
  have hmmO : m * m < O := by
    have h : ((m * m : ℕ) : ℤ) < O := by push_cast; linarith
    exact_mod_cast h
  have hk1m : (k + 1) * m ≤ m * m := Nat.mul_le_mul_right _ hk
  have hk1O : k + 1 < O := lt_of_le_of_lt (le_trans hk (Nat.le_mul_self m)) hmmO
  refine tab2s_HT hO1 54 55 75 75 72 71 9 cpT (k + 1) (k + 1) m _ hk (fun i j => (Border.bstep N k D Ad).2 i j)
    (NewIn m k N D Ad) (by decide) (by decide) (by decide) (fun τ h => h.2.2.2.2.1) (fun τ h => h.2.2.2.2.1)
    hk1O hk1O (le_trans hk1m C.hL) (lt_of_le_of_lt hk1m hmmO) (fun i _ j _ => bstep_snd_lt C i j)
    (by decide) (by decide) (by decide)
    (fun τ v h => ⟨by rw [setS_s_apply, if_neg (by decide)]; exact h.1, by rw [setS_s_apply, if_neg (by decide)]; exact h.2.1,
      by rw [setS_s_apply, if_neg (by decide)]; exact h.2.2.1, h.2.2.2.1,
      by rw [setS_s_apply, if_neg (by decide)]; exact h.2.2.2.2.1, h.2.2.2.2.2⟩)
    (fun τ v h => ⟨by rw [setS_s_apply, if_neg (by decide)]; exact h.1, by rw [setS_s_apply, if_neg (by decide)]; exact h.2.1,
      by rw [setS_s_apply, if_neg (by decide)]; exact h.2.2.1, h.2.2.2.1,
      by rw [setS_s_apply, if_neg (by decide)]; exact h.2.2.2.2.1, h.2.2.2.2.2⟩)
    (fun τ t v _ h => ⟨h.1, h.2.1, h.2.2.1, fun j hj l hl => by
      rw [setA_A, if_neg (fun e => absurd e.1 (by decide))]; exact h.2.2.2.1 j hj l hl,
      h.2.2.2.2.1, fun i hi j hj => by rw [setA_A, if_neg (fun e => absurd e.1 (by decide))]; exact h.2.2.2.2.2 i hi j hj⟩)
    (fun i hi j hj => ?_)
  refine HT.of_wp hO1 fun σ hg ⟨⟨h0', h53, h43, h8, h75, h12⟩, h54, h55⟩ => ⟨?_, by simp [cpT]; omega⟩
  unfold cpT NewIn
  hl_wp
  rw [h54, h55, h0']
  obtain ⟨-, i1, i2⟩ := C.idx_lt (i := i) (j := j) (by omega) (by omega)
  have ij : (i : ℤ) * m ≤ i * m + j := by linarith [(Nat.cast_nonneg j : (0 : ℤ) ≤ j)]
  simp only [toNat_lin, h12 i hi j hj]
  refine ⟨?_, ?_, by positivity, by exact_mod_cast i2, ?_⟩
  · rw [abs_of_nonneg (by positivity)]; linarith
  · rw [abs_of_nonneg (by positivity)]; linarith
  · refine ⟨⟨?_, ?_, ?_, h8, ?_, h12⟩, ?_, ?_, ?_⟩ <;> first | trivial | rfl | simp_all | (push_cast; ring)

/-- The operation count of a bordering step. -/
def bstepS (m k L : ℕ) : ℕ :=
  bdUS k L + (bdUS k L + (100 + k * (540 + 24 * L + 92) + (420 + 12 * L +
    (20 + k * (20 + k * (1180 + 36 * L + 160 + 12 * L + 12) + 12) +
    (20 + k * (420 + 12 * L + 160 + 12 * L + 12) + (20 + k * (420 + 12 * L + 160 + 12 * L + 12) +
    (480 + 12 * L + (20 + (k + 1) * (20 + (k + 1) * (360 + 12 * L + 160 + 12 * L + 12) + 12)))))))))

/-- **A bordering step as a triple.** -/
theorem bstepP_HT (hO1 : 1 ≤ O) {m k : ℕ} {N Ad : ℕ → ℕ → ℤ} {D B Bd : ℤ} (C : BdOK m k O L N D Ad B Bd)
    (hDp : 0 < D) :
    HT O L (StepIn m k N D Ad) bstepP
      (fun τ => NewIn m k N D Ad τ ∧ ∀ i < k + 1, ∀ j < k + 1, τ.A 9 (i * m + j) = (Border.bstep N k D Ad).2 i j)
      (bstepS m k L) := by
  have h1 := uP_HT hO1 C
  have h2 := wP_HT hO1 C
  have h3 := sP_HT hO1 C
  have h4 := dP_HT hO1 C
  have h5 := a2P_HT hO1 C hDp
  have h6 := colP_HT hO1 C
  have h7 := rowP_HT hO1 C
  have h8 := cornP_HT hO1 C
  have h9 := cpP_HT hO1 C
  exact HT.seq hO1 h1 (HT.seq hO1 h2 (HT.seq hO1 h3 (HT.seq hO1 h4 (HT.seq hO1 h5 (HT.seq hO1 h6
    (HT.seq hO1 h7 (HT.seq hO1 h8 h9)))))))

theorem bstepS_mono (m L : ℕ) {k k' : ℕ} (h : k ≤ k') : bstepS m k L ≤ bstepS m k' L := by
  unfold bstepS bdUS; gcongr

/-- The bounds of the bordering. -/
structure BordOK (m O L : ℕ) (N : ℕ → ℕ → ℤ) (B : ℤ) : Prop where
  hm : 1 ≤ m
  hB : 1 ≤ B
  hN : ∀ j l, |N j l| ≤ B
  hpos : ∀ k ≤ m, 0 < (Border.lead N k).det
  hV : 4 * (m : ℤ) ^ 2 * B ^ 2 * ((m.factorial : ℤ) * B ^ m) ^ 2 + 4 < O
  hL : m * m ≤ L

theorem BordOK.step {m O L : ℕ} {N : ℕ → ℕ → ℤ} {B : ℤ} (C : BordOK m O L N B) {k : ℕ} (hk : k < m) :
    BdOK m k O L N (Border.bord N k).1 (Border.bord N k).2 B ((m.factorial : ℤ) * B ^ m) ∧
      0 < (Border.bord N k).1 := by
  have hne : ∀ k' ≤ k, (Border.lead N k').det ≠ 0 := fun k' hk' => (C.hpos k' (by omega)).ne'
  obtain ⟨hD, hAd⟩ := bord_bound N C.hB C.hN hne
  have hBd1 : (1 : ℤ) ≤ (m.factorial : ℤ) * B ^ m :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m))
      (one_le_pow₀ C.hB)
  have hmono : (k.factorial : ℤ) * B ^ k ≤ (m.factorial : ℤ) * B ^ m :=
    mul_le_mul (by exact_mod_cast Nat.factorial_le hk.le) (pow_le_pow_right₀ C.hB hk.le)
      (by have := C.hB; positivity) (by positivity)
  refine ⟨⟨hk, C.hB, hBd1, C.hN, hD.trans hmono, fun i hi j hj => (hAd i j hi hj).trans hmono, C.hV, C.hL⟩, ?_⟩
  rw [(Border.bord_spec N k hne).1]
  exact C.hpos k (by omega)

/-- **The bordering as a triple**: determinant into `43`, adjugate into array `9`. -/
theorem bordP_HT (hO1 : 1 ≤ O) {m : ℕ} {N : ℕ → ℕ → ℤ} {B : ℤ} (C : BordOK m O L N B) :
    HT O L (fun τ => τ.s 0 = m ∧ ∀ j < m, ∀ l < m, τ.A 8 (j * m + l) = N j l) bordP
      (StepIn m m N (Border.bord N m).1 (Border.bord N m).2) (80 + (20 + m * (bstepS m m L + 12))) := by
  have hmO : m < O := by
    have hV := C.hV
    have h0 : (0 : ℤ) ≤ 4 * (m : ℤ) ^ 2 * B ^ 2 * ((m.factorial : ℤ) * B ^ m) ^ 2 := by have := C.hB; positivity
    have h1 : (m : ℤ) ≤ 4 * (m : ℤ) ^ 2 * B ^ 2 * ((m.factorial : ℤ) * B ^ m) ^ 2 := by
      have hm : (1 : ℤ) ≤ m := by exact_mod_cast C.hm
      have hBB : (1 : ℤ) ≤ B ^ 2 * ((m.factorial : ℤ) * B ^ m) ^ 2 := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ C.hB) (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
          (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m)) (one_le_pow₀ C.hB)))
      calc (m : ℤ) = (m : ℤ) * 1 * 1 := by ring
        _ ≤ (m : ℤ) * m * (B ^ 2 * ((m.factorial : ℤ) * B ^ m) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) hBB (by norm_num) (by positivity)
        _ ≤ 4 * (m : ℤ) ^ 2 * B ^ 2 * ((m.factorial : ℤ) * B ^ m) ^ 2 := by
          have : (0 : ℤ) ≤ (m : ℤ) * m * (B ^ 2 * ((m.factorial : ℤ) * B ^ m) ^ 2) := by positivity
          nlinarith
    have : (m : ℤ) < O := by linarith
    exact_mod_cast this
  have hm1 := C.hm
  have hi : HT O L (fun τ => τ.s 0 = m ∧ ∀ j < m, ∀ l < m, τ.A 8 (j * m + l) = N j l)
      (.op 43 .add (.c 1) (.c 0) : HS 96 24)
      (fun τ => τ.s 0 = m ∧ τ.s 43 = (Border.bord N 0).1 ∧ ∀ j < m, ∀ l < m, τ.A 8 (j * m + l) = N j l) 80 :=
    HT.op 43 .add (Arg.ok_c (by simp; omega)) (Arg.ok_c (by simp; omega)) fun σ _ ⟨h0, h8⟩ => by
      simp only [Arg.eval_c, Op.f, add_zero]
      exact ⟨by simp; omega, by decide, by rw [setS_s_apply, if_neg (by decide)]; exact h0, by simp [Border.bord], h8⟩
  refine HT.seq hO1 hi (HT.loop hO1 53 (.v 0) bstepP m _ (fun k τ => StepIn m k N (Border.bord N k).1
    (Border.bord N k).2 τ) (fun σ _ ⟨h0, h43, h8⟩ => ?_) (fun k hk => ?_) (fun τ h => h))
  · simp only [Arg.eval_v, setS_s_apply, show (0 : Fin 96) ≠ 53 by decide, if_false, h0]
    refine ⟨abs_nat_lt' hmO, by simp, ⟨?_, by simp, ?_, h8, fun i hi => absurd hi (by omega)⟩⟩
    · rw [setS_s_apply, if_neg (by decide)]; exact h0
    · rw [setS_s_apply, if_neg (by decide)]; exact h43
  · obtain ⟨Ck, hDp⟩ := C.step hk
    refine ((bstepP_HT hO1 Ck hDp).post fun τ ⟨⟨h0, h53, h43, h8, h75, h12⟩, h9⟩ => ⟨?_, ?_, ?_, ?_, h8, ?_⟩).weaken
      (bstepS_mono m L hk.le)
    · rw [h53, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl]; exact abs_nat_lt' (by omega)
    · rw [setS_s_apply, if_neg (by decide)]; exact h0
    · rw [setS_s_apply, if_pos rfl, h53]; push_cast; ring
    · rw [setS_s_apply, if_neg (by decide), h43]; rfl
    · intro i hi j hj; rw [setS_A, h9 i hi j hj]; rfl

end HL

end RM

end RegularSampling
