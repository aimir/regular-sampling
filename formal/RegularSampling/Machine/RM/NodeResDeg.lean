/-
  M5, node data: the residual degree `resDeg d v j = d − #{i ∈ E : A i j}` by a counted loop over `i`, keeping the
  powers `2^i` and `2^(i n + j)` (so that the loop body is straight-line).
-/
import RegularSampling.Machine.RM.NodeData

namespace RegularSampling
namespace RM
open scoped ENNReal
open Finset
noncomputable section
namespace Comp

/-- The residual-degree computation's registers: `n, d, E, A, j`, the result, the count, two bits, and the running powers `2^i`, `2^(i n + j)`, `2^n`. -/
def rdS (n d E A j res cnt b1 b2 p1 p2 pn : ℕ) : Fin 12 → ℕ := ![n, d, E, A, j, res, cnt, b1, b2, p1, p2, pn]

section rdSLemmas
variable (n d E A j res cnt b1 b2 p1 p2 pn v : ℕ)
@[simp] theorem rdS_0 : rdS n d E A j res cnt b1 b2 p1 p2 pn 0 = n := rfl
@[simp] theorem rdS_1 : rdS n d E A j res cnt b1 b2 p1 p2 pn 1 = d := rfl
@[simp] theorem rdS_2 : rdS n d E A j res cnt b1 b2 p1 p2 pn 2 = E := rfl
@[simp] theorem rdS_3 : rdS n d E A j res cnt b1 b2 p1 p2 pn 3 = A := rfl
@[simp] theorem rdS_4 : rdS n d E A j res cnt b1 b2 p1 p2 pn 4 = j := rfl
@[simp] theorem rdS_5 : rdS n d E A j res cnt b1 b2 p1 p2 pn 5 = res := rfl
@[simp] theorem rdS_6 : rdS n d E A j res cnt b1 b2 p1 p2 pn 6 = cnt := rfl
@[simp] theorem rdS_7 : rdS n d E A j res cnt b1 b2 p1 p2 pn 7 = b1 := rfl
@[simp] theorem rdS_8 : rdS n d E A j res cnt b1 b2 p1 p2 pn 8 = b2 := rfl
@[simp] theorem rdS_9 : rdS n d E A j res cnt b1 b2 p1 p2 pn 9 = p1 := rfl
@[simp] theorem rdS_10 : rdS n d E A j res cnt b1 b2 p1 p2 pn 10 = p2 := rfl
@[simp] theorem rdS_11 : rdS n d E A j res cnt b1 b2 p1 p2 pn 11 = pn := rfl
@[simp] theorem rdS_u0 : Function.update (rdS n d E A j res cnt b1 b2 p1 p2 pn) 0 v = rdS v d E A j res cnt b1 b2 p1 p2 pn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem rdS_u1 : Function.update (rdS n d E A j res cnt b1 b2 p1 p2 pn) 1 v = rdS n v E A j res cnt b1 b2 p1 p2 pn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem rdS_u2 : Function.update (rdS n d E A j res cnt b1 b2 p1 p2 pn) 2 v = rdS n d v A j res cnt b1 b2 p1 p2 pn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem rdS_u3 : Function.update (rdS n d E A j res cnt b1 b2 p1 p2 pn) 3 v = rdS n d E v j res cnt b1 b2 p1 p2 pn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem rdS_u4 : Function.update (rdS n d E A j res cnt b1 b2 p1 p2 pn) 4 v = rdS n d E A v res cnt b1 b2 p1 p2 pn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem rdS_u5 : Function.update (rdS n d E A j res cnt b1 b2 p1 p2 pn) 5 v = rdS n d E A j v cnt b1 b2 p1 p2 pn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem rdS_u6 : Function.update (rdS n d E A j res cnt b1 b2 p1 p2 pn) 6 v = rdS n d E A j res v b1 b2 p1 p2 pn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem rdS_u7 : Function.update (rdS n d E A j res cnt b1 b2 p1 p2 pn) 7 v = rdS n d E A j res cnt v b2 p1 p2 pn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem rdS_u8 : Function.update (rdS n d E A j res cnt b1 b2 p1 p2 pn) 8 v = rdS n d E A j res cnt b1 v p1 p2 pn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem rdS_u9 : Function.update (rdS n d E A j res cnt b1 b2 p1 p2 pn) 9 v = rdS n d E A j res cnt b1 b2 v p2 pn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem rdS_u10 : Function.update (rdS n d E A j res cnt b1 b2 p1 p2 pn) 10 v = rdS n d E A j res cnt b1 b2 p1 v pn := by
  funext j; fin_cases j <;> rfl
@[simp] theorem rdS_u11 : Function.update (rdS n d E A j res cnt b1 b2 p1 p2 pn) 11 v = rdS n d E A j res cnt b1 b2 p1 p2 v := by
  funext j; fin_cases j <;> rfl
end rdSLemmas


/-- Set up: `2^n`, `2^j`, `p₁ = 1`, `cnt = 0`. -/
def rdInit : LS 12 :=
  .seq (pow2L 11 0) (.seq (pow2L 10 4) (.seq (.assign 9 (.const 1)) (.assign 6 (.const 0))))

/-- One step: `b₁ = [i ∈ E]`, `b₂ = A i j`, `cnt += b₁ b₂`, advance the powers. -/
def rdBody : LS 12 :=
  .seq (.assign 7 (.bin .mod (.bin .div (.var 2) (.var 9)) (.const 2)))
    (.seq (.assign 8 (.bin .mod (.bin .div (.var 3) (.var 10)) (.const 2)))
      (.seq (.assign 6 (.bin .add (.var 6) (.bin .mul (.var 7) (.var 8))))
        (.seq (.assign 9 (.bin .mul (.const 2) (.var 9))) (.assign 10 (.bin .mul (.var 10) (.var 11))))))

/-- Finish: `res = d − cnt`, clear the scratch. -/
def rdFin : LS 12 :=
  .seq (.assign 5 (.bin .sub (.var 1) (.var 6))) (.seq (.assign 6 (.const 0)) (.seq (.assign 7 (.const 0))
    (.seq (.assign 8 (.const 0)) (.seq (.assign 9 (.const 0)) (.seq (.assign 10 (.const 0)) (.assign 11 (.const 0)))))))

/-- **The residual degree of `j`.** -/
def rdL : LS 12 := .seq rdInit (.seq (.rep (.var 0) rdBody) rdFin)

/-- The count after `k` steps. -/
def rdC (E A n j k : ℕ) : ℕ := ∑ i ∈ range k, (E / 2 ^ i) % 2 * ((A / 2 ^ (i * n + j)) % 2)

section Exec
variable (n d E A j : ℕ)

theorem exec_rdInit : rdInit.exec (rdS n d E A j 0 0 0 0 0 0 0) = rdS n d E A j 0 0 0 0 1 (2 ^ j) (2 ^ n) := by
  simp only [rdInit, LS.exec]
  rw [exec_pow2L 11 0 (by decide), exec_pow2L 10 4 (by decide)]
  simp [LE.eval]

theorem exec_rdBody (r c x y k : ℕ) :
    rdBody.exec (rdS n d E A j r c x y (2 ^ k) (2 ^ (k * n + j)) (2 ^ n)) =
      rdS n d E A j r (c + (E / 2 ^ k) % 2 * ((A / 2 ^ (k * n + j)) % 2)) ((E / 2 ^ k) % 2)
        ((A / 2 ^ (k * n + j)) % 2) (2 ^ (k + 1)) (2 ^ ((k + 1) * n + j)) (2 ^ n) := by
  rw [show (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k by ring,
    show (2 : ℕ) ^ ((k + 1) * n + j) = 2 ^ (k * n + j) * 2 ^ n by rw [← pow_add]; ring_nf]
  simp only [rdBody, LS.exec, LE.eval, BOp.f, rdS_0, rdS_1, rdS_2, rdS_3, rdS_6, rdS_7, rdS_8, rdS_9, rdS_10,
    rdS_11, rdS_u6, rdS_u7, rdS_u8, rdS_u9, rdS_u10]

theorem iter_rdBody : ∀ k, (rdBody.exec)^[k] (rdS n d E A j 0 0 0 0 1 (2 ^ j) (2 ^ n)) =
    rdS n d E A j 0 (rdC E A n j k) (if k = 0 then 0 else (E / 2 ^ (k - 1)) % 2)
      (if k = 0 then 0 else (A / 2 ^ ((k - 1) * n + j)) % 2) (2 ^ k) (2 ^ (k * n + j)) (2 ^ n)
  | 0 => by simp [rdC]
  | k + 1 => by
    rw [Function.iterate_succ_apply', iter_rdBody k, exec_rdBody]
    simp [rdC, sum_range_succ]

theorem exec_rdL : rdL.exec (rdS n d E A j 0 0 0 0 0 0 0) = rdS n d E A j (d - rdC E A n j n) 0 0 0 0 0 0 := by
  simp only [rdL, LS.exec]
  rw [exec_rdInit]
  simp only [LE.eval, rdS_0]
  rw [iter_rdBody]
  simp [rdFin, LS.exec, LE.eval, BOp.f]

end Exec

/-- The count is the number of exposed `i` with `A i j`. -/
theorem rdC_enc {n : ℕ} (v : RegNode n) (jj : Fin n) :
    rdC (encE v.E) (encA v.A) n jj n = (v.E.filter (fun i => v.A i jj = true)).card := by
  have hf : v.E.filter (fun i => v.A i jj = true) = univ.filter (fun i => i ∈ v.E ∧ v.A i jj = true) := by
    ext i; simp
  rw [rdC, ← Fin.sum_univ_eq_sum_range (fun i => (encE v.E / 2 ^ i) % 2 * ((encA v.A / 2 ^ (i * n + jj)) % 2)),
    hf, card_filter]
  refine sum_congr rfl fun i _ => ?_
  rw [encE_bit, encA_bit]
  by_cases h1 : i ∈ v.E <;> by_cases h2 : v.A i jj = true <;> simp [h1, h2]

theorem exec_rdL_node {n : ℕ} (d : ℕ) (v : RegNode n) (jj : Fin n) :
    rdL.exec (rdS n d (encE v.E) (encA v.A) jj 0 0 0 0 0 0 0) =
      rdS n d (encE v.E) (encA v.A) jj (v.resDeg d jj) 0 0 0 0 0 0 := by
  rw [exec_rdL, rdC_enc]; rfl

/-! ### Costs -/

theorem steps_pow2L {a : ℕ} (dst src : Fin a) (h : dst ≠ src) (σ : Fin a → ℕ) :
    (pow2L dst src).steps σ ≤ 12 * σ src + 6 := by
  simp only [pow2L, LS.steps, LE.steps, LS.exec, LE.eval]
  rw [Function.update_of_ne (Ne.symm h)]
  have := LSK.repSteps_le (pow2Body dst).steps (pow2Body dst).exec 6 (σ src) (Function.update σ dst 1)
    (fun _ _ => by simp [pow2Body, LS.steps, LE.steps])
  omega

theorem mb_pow2L {a : ℕ} (dst src : Fin a) (h : dst ≠ src) (σ : Fin a → ℕ) :
    (pow2L dst src).mb σ ≤ σ src + 2 := by
  have e1 : (pow2L dst src).mb σ = max (Nat.size 1)
      ((LS.rep (.var src) (pow2Body dst)).mb (Function.update σ dst 1)) := rfl
  have h1 := LSK.mb_rep_le (.var src) (pow2Body dst) (Function.update σ dst 1) (σ src + 2) (fun k hk => by
    simp only [LE.eval] at hk
    rw [Function.update_of_ne (Ne.symm h)] at hk
    rw [iter_pow2Body]
    simp only [pow2Body, LS.mb, LE.mb, LE.eval, BOp.f, Function.update_self]
    have hs : Nat.size (2 * 2 ^ k) ≤ k + 2 := by
      rw [← pow_succ', Nat.size_pow]
    have h2 : Nat.size 2 = 2 := by decide
    rw [h2]
    omega)
  rw [e1]
  have h0 : (LE.var src : LE a).mb (Function.update σ dst 1) = 0 := rfl
  rw [h0] at h1
  simp only [Nat.size_one]
  omega

theorem rdC_le (E A n j k : ℕ) : rdC E A n j k ≤ k := by
  unfold rdC
  calc ∑ i ∈ range k, (E / 2 ^ i) % 2 * ((A / 2 ^ (i * n + j)) % 2) ≤ ∑ _i ∈ range k, 1 := by
        gcongr with i
        have h1 : (E / 2 ^ i) % 2 ≤ 1 := by omega
        have h2 : (A / 2 ^ (i * n + j)) % 2 ≤ 1 := by omega
        exact (Nat.mul_le_mul h1 h2).trans (by norm_num)
    _ = k := by simp

theorem steps_rdL (n d E A j : ℕ) : rdL.steps (rdS n d E A j 0 0 0 0 0 0 0) ≤ 60 * n + 12 * j + 60 := by
  have e1 : rdL.steps (rdS n d E A j 0 0 0 0 0 0 0) = rdInit.steps (rdS n d E A j 0 0 0 0 0 0 0) +
      ((LS.rep (.var 0) rdBody).steps (rdInit.exec (rdS n d E A j 0 0 0 0 0 0 0)) +
        rdFin.steps ((LS.rep (.var 0) rdBody).exec (rdInit.exec (rdS n d E A j 0 0 0 0 0 0 0)))) := rfl
  have h1 : rdInit.steps (rdS n d E A j 0 0 0 0 0 0 0) ≤ 12 * n + 12 * j + 18 := by
    have e2 : rdInit.steps (rdS n d E A j 0 0 0 0 0 0 0) = (pow2L 11 0).steps (rdS n d E A j 0 0 0 0 0 0 0) +
        ((pow2L 10 4).steps ((pow2L 11 0).exec (rdS n d E A j 0 0 0 0 0 0 0)) + (3 + 3)) := rfl
    have a1 := steps_pow2L 11 0 (by decide) (rdS n d E A j 0 0 0 0 0 0 0)
    have a2 := steps_pow2L 10 4 (by decide) ((pow2L 11 0).exec (rdS n d E A j 0 0 0 0 0 0 0))
    rw [exec_pow2L 11 0 (by decide)] at a2 e2
    simp only [rdS_0, rdS_u11, rdS_4] at a1 a2 e2
    omega
  rw [exec_rdInit] at e1
  have h2 := LSK.steps_rep_le (.var 0) rdBody (rdS n d E A j 0 0 0 0 1 (2 ^ j) (2 ^ n)) 39 (fun k _ => by
    rw [iter_rdBody]; simp [rdBody, LS.steps, LE.steps])
  have h3 : ∀ τ, rdFin.steps τ ≤ 24 := fun τ => by simp [rdFin, LS.steps, LE.steps]
  simp only [LE.eval, rdS_0, LE.steps] at h2
  have := h3 ((LS.rep (.var 0) rdBody).exec (rdS n d E A j 0 0 0 0 1 (2 ^ j) (2 ^ n)))
  omega

theorem size_le_of_lt_pow {x k : ℕ} (h : x < 2 ^ k) : Nat.size x ≤ k := Nat.size_le.2 h

/-- **Bits of the residual-degree program**, with inputs of at most `M ≥ n² + n + 1` bits. -/
theorem mb_rdL (n d E A j M : ℕ) (hn : n * n + n + 1 ≤ M) (hd : Nat.size d ≤ M) (hE : Nat.size E ≤ M)
    (hA : Nat.size A ≤ M) (hj : j < n) :
    rdL.mb (rdS n d E A j 0 0 0 0 0 0 0) ≤ 4 * M + 6 := by
  have e1 : rdL.mb (rdS n d E A j 0 0 0 0 0 0 0) = max (rdInit.mb (rdS n d E A j 0 0 0 0 0 0 0))
      (max ((LS.rep (.var 0) rdBody).mb (rdInit.exec (rdS n d E A j 0 0 0 0 0 0 0)))
        (rdFin.mb ((LS.rep (.var 0) rdBody).exec (rdInit.exec (rdS n d E A j 0 0 0 0 0 0 0))))) := rfl
  have hsn : Nat.size n ≤ M := (size_le_of_lt_pow Nat.lt_two_pow_self).trans (by nlinarith)
  -- the setup
  have h1 : rdInit.mb (rdS n d E A j 0 0 0 0 0 0 0) ≤ 4 * M + 6 := by
    have e2 : rdInit.mb (rdS n d E A j 0 0 0 0 0 0 0) = max ((pow2L 11 0).mb (rdS n d E A j 0 0 0 0 0 0 0))
        (max ((pow2L 10 4).mb ((pow2L 11 0).exec (rdS n d E A j 0 0 0 0 0 0 0)))
          (max (Nat.size 1) (Nat.size 0))) := rfl
    have a1 := mb_pow2L 11 0 (by decide) (rdS n d E A j 0 0 0 0 0 0 0)
    have a2 := mb_pow2L 10 4 (by decide) ((pow2L 11 0).exec (rdS n d E A j 0 0 0 0 0 0 0))
    rw [exec_pow2L 11 0 (by decide)] at a2 e2
    simp only [rdS_0, rdS_u11, rdS_4, Nat.size_one, Nat.size_zero] at a1 a2 e2
    omega
  rw [exec_rdInit] at e1
  -- the loop
  have h2 := LSK.mb_rep_le (.var 0) rdBody (rdS n d E A j 0 0 0 0 1 (2 ^ j) (2 ^ n)) (4 * M + 6) (fun k hk => by
    simp only [LE.eval, rdS_0] at hk
    rw [iter_rdBody]
    have hsz : ∀ r, Nat.size ((rdS n d E A j 0 (rdC E A n j k) (if k = 0 then 0 else (E / 2 ^ (k - 1)) % 2)
        (if k = 0 then 0 else (A / 2 ^ ((k - 1) * n + j)) % 2) (2 ^ k) (2 ^ (k * n + j)) (2 ^ n)) r) ≤ M := by
      have s1 : Nat.size (rdC E A n j k) ≤ M := (Nat.size_le_size ((rdC_le E A n j k).trans hk.le)).trans hsn
      have s2 : ∀ x, x ≤ 1 → Nat.size x ≤ M := fun x hx => (Nat.size_le_size hx).trans (by simp; omega)
      have s3 : Nat.size (2 ^ k) ≤ M := by rw [Nat.size_pow]; nlinarith
      have s4 : Nat.size (2 ^ (k * n + j)) ≤ M := by rw [Nat.size_pow]; nlinarith
      have s5 : Nat.size (2 ^ n) ≤ M := by rw [Nat.size_pow]; nlinarith
      have s6 : Nat.size j ≤ M := (Nat.size_le_size hj.le).trans hsn
      have s7 : Nat.size 0 ≤ M := by simp
      have s8 : ∀ x : ℕ, Nat.size (x % 2) ≤ M := fun x => s2 _ (Nat.lt_succ_iff.1 (Nat.mod_lt _ two_pos))
      have s9 : ∀ (c : Prop) [Decidable c] (x : ℕ), Nat.size (if c then 0 else x % 2) ≤ M := by
        intro c _ x; split_ifs; exacts [s7, s8 x]
      intro r; fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rdS_0, rdS_1, rdS_2, rdS_3,
        rdS_4, rdS_5, rdS_6, rdS_7, rdS_8, rdS_9, rdS_10, rdS_11] <;> first | assumption | exact s9 _ _
    have h := (LS.size_exec_le rdBody (by simp [rdBody, LS.Straight]) _ hsz).2
    have hb : rdBody.bm M ≤ 4 * M + 6 := by
      have h2s : Nat.size 2 = 2 := by decide
      simp only [rdBody, LS.bm, LS.bv, LE.bm, LE.bb, BOp.bb, h2s]
      omega
    exact h.trans hb)
  have h0 : (LE.var 0 : LE 12).mb (rdS n d E A j 0 0 0 0 1 (2 ^ j) (2 ^ n)) = 0 := rfl
  rw [h0] at h2
  -- the finish
  have h3 : ∀ τ : Fin 12 → ℕ, Nat.size (τ 1) ≤ M → rdFin.mb τ ≤ 4 * M + 6 := by
    intro τ hτ
    have := Nat.size_le_size (Nat.sub_le (τ 1) (τ 6))
    have e3 : rdFin.mb τ = max (max (max 0 0) (Nat.size (τ 1 - τ 6))) (max (Nat.size 0) (max (Nat.size 0)
        (max (Nat.size 0) (max (Nat.size 0) (max (Nat.size 0) (Nat.size 0)))))) := rfl
    rw [e3, Nat.size_zero]
    omega
  have h3' := h3 ((LS.rep (.var 0) rdBody).exec (rdS n d E A j 0 0 0 0 1 (2 ^ j) (2 ^ n))) (by
    rw [LSK.exec_rep]; simp only [LE.eval, rdS_0]; rw [iter_rdBody]; simpa using hd)
  rw [e1]
  omega

end Comp
end
end RM
end RegularSampling
