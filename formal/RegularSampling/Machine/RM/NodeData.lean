/-
  M5, node data: a node `v : RegNode n` is kept as its exposed set `E` and its decided entries `A`, each as a bit
  string (`encE`, `encA`); LOOP macros read single bits (`pow2L`, `getBitL`).
-/
import RegularSampling.Machine.RM.LSKit
import RegularSampling.Full.Algorithm

namespace RegularSampling
namespace RM
open scoped ENNReal
open Finset
noncomputable section
namespace Comp

/-! ### Bit strings -/

/-- Reading bit `j` of `Σ_{i<N} b_i 2^i`. -/
theorem bits_sum_div_mod (b : ℕ → Bool) : ∀ (N j : ℕ), j < N →
    ((∑ i ∈ range N, (b i).toNat * 2 ^ i) / 2 ^ j) % 2 = (b j).toNat := by
  intro N
  induction N with
  | zero => intro j hj; omega
  | succ N ih =>
    intro j hj
    rw [sum_range_succ]
    rcases Nat.lt_or_ge j N with h | h
    · have hdiv : 2 ^ (j + 1) ∣ (b N).toNat * 2 ^ N := Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) _
      obtain ⟨c, hc⟩ := hdiv
      rw [hc]
      have : (∑ i ∈ range N, (b i).toNat * 2 ^ i + 2 ^ (j + 1) * c) / 2 ^ j =
          (∑ i ∈ range N, (b i).toNat * 2 ^ i) / 2 ^ j + 2 * c := by
        rw [pow_succ, show 2 ^ j * 2 * c = 2 ^ j * (2 * c) by ring, Nat.add_mul_div_left _ _ (by positivity)]
      rw [this, Nat.add_mul_mod_self_left, ih j h]
    · have hj' : j = N := by omega
      subst hj'
      have hlt : ∑ i ∈ range j, (b i).toNat * 2 ^ i < 2 ^ j := by
        calc ∑ i ∈ range j, (b i).toNat * 2 ^ i ≤ ∑ i ∈ range j, 2 ^ i := by
              gcongr with i; cases b i <;> simp
          _ < 2 ^ j := by
              have := Nat.geomSum_lt (show 2 ≤ 2 by norm_num) (s := range j) (fun k hk => mem_range.1 hk)
              simpa using this
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
      cases b j <;> simp

theorem bits_sum_lt (b : ℕ → Bool) (N : ℕ) : ∑ i ∈ range N, (b i).toNat * 2 ^ i < 2 ^ N := by
  calc ∑ i ∈ range N, (b i).toNat * 2 ^ i ≤ ∑ i ∈ range N, 2 ^ i := by
        gcongr with i; cases b i <;> simp
    _ < 2 ^ N := by
        have := Nat.geomSum_lt (show 2 ≤ 2 by norm_num) (s := range N) (fun k hk => mem_range.1 hk)
        simpa using this

/-! ### Node encodings -/

variable {n : ℕ}

/-- The exposed set as a bit string. -/
def encE (E : Finset (Fin n)) : ℕ := ∑ i ∈ range n, (decide (∃ h : i < n, (⟨i, h⟩ : Fin n) ∈ E)).toNat * 2 ^ i

/-- The decided entries as a bit string: entry `(i, j)` at position `i n + j`. -/
def encA (A : Fin n → Fin n → Bool) : ℕ :=
  ∑ t ∈ range (n * n), (if h : t < n * n then A ⟨t / n, Nat.div_lt_of_lt_mul h⟩
    ⟨t % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at h))⟩ else false).toNat * 2 ^ t

theorem encE_bit (E : Finset (Fin n)) (i : Fin n) : (encE E / 2 ^ (i : ℕ)) % 2 = (decide (i ∈ E)).toNat := by
  rw [encE, bits_sum_div_mod _ n i i.2]
  congr 2
  exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩

theorem encA_bit (A : Fin n → Fin n → Bool) (i j : Fin n) : (encA A / 2 ^ ((i : ℕ) * n + j)) % 2 = (A i j).toNat := by
  have hlt : (i : ℕ) * n + j < n * n := by
    have := i.2; have := j.2; nlinarith
  rw [encA, bits_sum_div_mod _ (n * n) _ hlt, dif_pos hlt]
  have hn : 0 < n := by have := j.2; omega
  have h1 : ((i : ℕ) * n + j) / n = i := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.2, zero_add]
  have h2 : ((i : ℕ) * n + j) % n = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
  congr 2 <;> ext <;> simp [h1, h2]

theorem encE_lt (E : Finset (Fin n)) : encE E < 2 ^ n := bits_sum_lt _ n
theorem encA_lt (A : Fin n → Fin n → Bool) : encA A < 2 ^ (n * n) := bits_sum_lt _ (n * n)

/-! ### Reading bits -/

variable {a : ℕ}

/-- `dst := 2 dst`. -/
def pow2Body (dst : Fin a) : LS a := .assign dst (.bin .mul (.const 2) (.var dst))

/-- `dst := 2^src`. -/
def pow2L (dst src : Fin a) : LS a := .seq (.assign dst (.const 1)) (.rep (.var src) (pow2Body dst))

theorem iter_pow2Body (dst : Fin a) (σ : Fin a → ℕ) :
    ∀ k, ((pow2Body dst).exec)^[k] (Function.update σ dst 1) = Function.update σ dst (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iter_pow2Body dst σ k]
    simp only [pow2Body, LS.exec, LE.eval, BOp.f, Function.update_self, Function.update_idem, pow_succ, mul_comm]

theorem exec_pow2L (dst src : Fin a) (h : dst ≠ src) (σ : Fin a → ℕ) :
    (pow2L dst src).exec σ = Function.update σ dst (2 ^ σ src) := by
  simp only [pow2L, LS.exec, LE.eval]
  rw [Function.update_of_ne (Ne.symm h)]
  exact iter_pow2Body dst σ _

/-- `dst := ⌊x / 2^idx⌋ mod 2`, using `tmp`. -/
def getBitL (dst x idx tmp : Fin a) : LS a :=
  .seq (pow2L tmp idx) (.assign dst (.bin .mod (.bin .div (.var x) (.var tmp)) (.const 2)))

theorem exec_getBitL (dst x idx tmp : Fin a) (h1 : tmp ≠ idx) (h2 : x ≠ tmp) (σ : Fin a → ℕ) :
    (getBitL dst x idx tmp).exec σ =
      Function.update (Function.update σ tmp (2 ^ σ idx)) dst ((σ x / 2 ^ σ idx) % 2) := by
  simp only [getBitL, LS.exec, LE.eval, BOp.f]
  rw [exec_pow2L tmp idx h1, Function.update_self, Function.update_of_ne h2]

end Comp
end
end RM
end RegularSampling
