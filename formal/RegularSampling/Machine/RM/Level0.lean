/-
  M5, layer F3: level 0. The abstract state is the register file `Regs r = Fin r → ℕ` (abstraction `regs`), on
  column lists in normal form (no zero top column), whose width is then `wd (regs cs)`, the largest bit length. Each
  register micro-op followed by `normalize` is an operation of level 0; the tests and the coin step likewise.
-/
import RegularSampling.Machine.RM.DetA

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

noncomputable section

variable {r : ℕ}

/-- Register files. -/
abbrev Regs (r : ℕ) := Fin r → ℕ

/-- The register values of a column list. -/
def regs (cs : List (Col r)) : Regs r := fun i => val cs i

/-- The width of a register file: the largest bit length. -/
def wd (v : Regs r) : ℕ := Finset.univ.sup fun i => Nat.size (v i)

theorem size_val_le (cs : List (Col r)) (i : Fin r) : Nat.size (val cs i) ≤ cs.length :=
  Nat.size_le.mpr (val_lt cs i)

theorem wd_le_length (cs : List (Col r)) : wd (regs cs) ≤ cs.length :=
  Finset.sup_le fun i _ => size_val_le cs i

theorem val_append_singleton (l : List (Col r)) (c : Col r) (i : Fin r) :
    val (l ++ [c]) i = val l i + 2 ^ l.length * (c i).toNat := by
  induction l with
  | nil => simp [val_cons]
  | cons d l ih => rw [List.cons_append, val_cons, ih, val_cons, List.length_cons, pow_succ]; ring

/-- In normal form the width is the largest bit length. -/
theorem length_eq_wd (cs : List (Col r)) (h : NF cs) : cs.length = wd (regs cs) := by
  refine le_antisymm ?_ (wd_le_length cs)
  rcases List.eq_nil_or_concat cs with hc | ⟨l, c, hc⟩
  · subst hc; simp
  · subst hc
    rw [List.concat_eq_append] at h ⊢
    have hne : c ≠ zcol := by
      have := h (by simp); simpa using this
    obtain ⟨i, hi⟩ : ∃ i, c i = true := by
      by_contra hn; push_neg at hn
      exact hne (funext fun i => by simpa using hn i)
    have hv : 2 ^ l.length ≤ val (l ++ [c]) i := by
      rw [val_append_singleton, hi]; simp
    have hs : (l ++ [c]).length ≤ Nat.size (val (l ++ [c]) i) := by
      rw [List.length_append, List.length_singleton]
      by_contra hlt; push_neg at hlt
      have := Nat.size_le.mp (Nat.lt_succ_iff.mp hlt)
      omega
    exact hs.trans (Finset.le_sup (f := fun i => Nat.size (val (l ++ [c]) i)) (Finset.mem_univ i))

/-- The cost bound of one micro-step and normalization. -/
def stepK (v : Regs r) : ℕ := (wd v + 1) + 4 * (wd v + 2) ^ 2

/-- A micro-op followed by normalization. -/
def mop (o : ColOp r) : Code r := .seq (.op o) normalize

theorem mop_det (o : ColOp r) : DetCode (mop o) (fun cs => trimAll (o.apply cs))
    fun cs => (cs.length + 1 : ℝ≥0∞) + 4 * ((o.apply cs).length + 1) ^ 2 :=
  (DetCode.op o).seq normalize_det

/-- A level-0 operation from a micro-op that acts on the registers by `g` and widens by at most one column. -/
def mopImpl (o : ColOp r) (g : Regs r → Regs r) (hg : ∀ cs, NF cs → regs (o.apply cs) = g (regs cs))
    (hlen : ∀ cs, (o.apply cs).length ≤ cs.length + 1) : OpImpl regs NF g stepK :=
  (mop_det o).toOpImpl g stepK
    (fun cs hcs => ⟨trimAll_nf _, by funext i; simp only [regs, val_trimAll]; exact congrFun (hg cs hcs) i⟩)
    (fun cs hcs => by
      have h1 := length_eq_wd cs hcs
      have h2 := hlen cs
      have key : (cs.length + 1) + 4 * ((o.apply cs).length + 1) ^ 2 ≤ stepK (regs cs) := by
        rw [stepK, ← h1]
        have : (o.apply cs).length + 1 ≤ cs.length + 2 := by omega
        have := Nat.pow_le_pow_left this 2
        omega
      exact_mod_cast key)

/-! ### The micro-ops at level 0 -/

theorem regs_update_of {cs cs' : List (Col r)} {k : Fin r} {x : ℕ} (hk : val cs' k = x)
    (hl : ∀ l, l ≠ k → val cs' l = val cs l) : regs cs' = Function.update (regs cs) k x := by
  funext l
  by_cases h : l = k
  · subst h; simp [regs, hk]
  · simp [regs, h, hl l h]

/-- `R_k := R_i`. -/
def copyI (i k : Fin r) : OpImpl regs NF (fun v => Function.update v k (v i)) stepK :=
  mopImpl (copyOp i k) _ (fun cs _ => by
      obtain ⟨-, h1, h2⟩ := copyOp_spec i k cs; exact regs_update_of h1 h2)
    (fun cs => by rw [(copyOp_spec i k cs).1]; omega)

/-- `R_k := 0`. -/
def zeroI (k : Fin r) : OpImpl regs NF (fun v => Function.update v k 0) stepK :=
  mopImpl (zeroOp k) _ (fun cs _ => by
      obtain ⟨-, h1, h2⟩ := zeroOp_spec k cs; exact regs_update_of h1 h2)
    (fun cs => by rw [(zeroOp_spec k cs).1]; omega)

/-- `R_k := R_i + R_j`. -/
def addI (i j k : Fin r) : OpImpl regs NF (fun v => Function.update v k (v i + v j)) stepK :=
  mopImpl (addOp i j k) _ (fun cs _ => by
      obtain ⟨h1, h2, -⟩ := addOp_spec i j k cs; exact regs_update_of h1 h2)
    (fun cs => by rw [(addOp_spec i j k cs).2.2]; split_ifs <;> omega)

/-- `R_k := 2 R_k + b`. -/
def shlI (k : Fin r) (b : Bool) : OpImpl regs NF (fun v => Function.update v k (2 * v k + b.toNat)) stepK :=
  mopImpl (shlOp k b) _ (fun cs _ => by
      obtain ⟨h1, h2, -⟩ := shlOp_spec k b cs; exact regs_update_of h1 h2)
    (fun cs => by rw [(shlOp_spec k b cs).2.2]; split_ifs <;> omega)

/-- `R_k := R_k / 2`. -/
def shrI (k : Fin r) : OpImpl regs NF (fun v => Function.update v k (v k / 2)) stepK :=
  mopImpl (shrOp k) _ (fun cs _ => by
      obtain ⟨-, h1, h2⟩ := shrOp_spec k cs; exact regs_update_of h1 h2)
    (fun cs => by rw [(shrOp_spec k cs).1]; omega)

/-- The result of `subOp`: `R_i − R_j`, or `R_i + 2^width − R_j` on underflow. -/
def subRes (i j : Fin r) (v : Regs r) : ℕ := if v j ≤ v i then v i - v j else v i + 2 ^ wd v - v j

theorem subOp_full (i j k : Fin r) (cs : List (Col r)) (hcs : NF cs) :
    val ((subOp i j k).apply cs) k = subRes i j (regs cs) ∧
      (∀ l, l ≠ k → val ((subOp i j k).apply cs) l = val cs l) ∧
      ((subOp i j k).apply cs).length = cs.length := by
  rw [subOp, mealy_apply]
  obtain ⟨h1, h2, h3⟩ := subRun_spec i j k cs false
  refine ⟨?_, h2, h3⟩
  have hlt := val_lt (mealyRun (subF i j k) (fun _ => []) false cs) k
  rw [h3] at hlt
  have hli := val_lt cs i
  have hlj := val_lt cs j
  rw [subRes, ← length_eq_wd cs hcs]
  show _ = if val cs j ≤ val cs i then val cs i - val cs j else val cs i + 2 ^ cs.length - val cs j
  simp only [Bool.toNat_false, add_zero] at h1
  by_cases hji : val cs j ≤ val cs i
  · rw [if_pos hji]
    cases hb : mealyFin (subF i j k) false cs
    · simp only [hb, Bool.toNat_false, mul_zero, add_zero] at h1; omega
    · simp only [hb, Bool.toNat_true, mul_one] at h1; omega
  · rw [if_neg hji]
    cases hb : mealyFin (subF i j k) false cs
    · simp only [hb, Bool.toNat_false, mul_zero, add_zero] at h1; omega
    · simp only [hb, Bool.toNat_true, mul_one] at h1; omega

/-- `R_k := R_i − R_j` (meaningful when `R_j ≤ R_i`). -/
def subI (i j k : Fin r) : OpImpl regs NF (fun v => Function.update v k (subRes i j v)) stepK :=
  mopImpl (subOp i j k) _ (fun cs hcs => by
      obtain ⟨h1, h2, -⟩ := subOp_full i j k cs hcs; exact regs_update_of h1 h2)
    (fun cs => by rw [subOp, mealy_apply, (subRun_spec i j k cs false).2.2]; omega)

/-! ### Tests at level 0 -/

/-- The cost bound of a test. -/
def testK (v : Regs r) : ℕ := 2 * (wd v + 1)

/-- A level-0 test from a test step (the identity on the columns) whose acceptance is `tst` of the registers. -/
def testImpl (t : ColOp r) (acc : OpSt r → Bool) (tst : Regs r → Bool) (ht : ∀ cs, t.apply cs = cs)
    (hacc : ∀ cs, acc (t.final cs) = tst (regs cs)) : TestImpl regs NF tst testK :=
  ⟨.op nopOp, t, acc, fun cs hcs => by
    have hpt := (DetCode.op (nopOp : ColOp r) cs).1
    rw [nopOp_apply] at hpt
    refine ⟨fun G => hpt (fun y => G (regs y)), fun y hy => ?_, ?_⟩
    · rw [hpt.dist_ne hy]; exact ⟨hcs, rfl, hacc cs, ht cs⟩
    · rw [Code.cost_den_op, hpt (fun y => (y.length + 1 : ℝ≥0∞)), length_eq_wd cs hcs]
      have : ((wd (regs cs) + 1) + (wd (regs cs) + 1) : ℕ) ≤ testK (regs cs) := by rw [testK]; omega
      exact_mod_cast this⟩

/-- `R_i < R_j`. -/
def ltT (i j : Fin r) : TestImpl regs NF (fun v => decide (v i < v j)) testK :=
  testImpl (ltTest i j) bof _ (fun cs => testOp_apply _ _ cs) (fun cs => ltTest_spec i j cs)

/-- `R_i = 0`. -/
def zeroT (i : Fin r) : TestImpl regs NF (fun v => decide (v i = 0)) testK :=
  testImpl (zeroTest i) bof _ (fun cs => testOp_apply _ _ cs) (fun cs => zeroTest_spec i cs)

/-- `R_i` is odd. -/
def oddT (i : Fin r) : TestImpl regs NF (fun v => decide (v i % 2 = 1)) testK :=
  testImpl (oddTest i) oddAcc _ (fun cs => oddTest_apply i cs) (fun cs => oddAcc_final i cs)

/-! ### The coin -/

/-- The cost bound of the coin step. -/
def coinK (v : Regs r) : ℕ := stepK v + 1

/-- `R_k := 2 R_k + coin`. -/
def coinI (k : Fin r) : RndImpl regs NF (fun b v => Function.update v k (2 * v k + b.toNat)) coinK where
  code := .seq (.rnd fun b => shlOp k b) normalize
  spec cs hcs := by
    have hn := (normalize_det (r := r))
    have hsh : ∀ b, regs (trimAll ((shlOp k b).apply cs)) = Function.update (regs cs) k (2 * regs cs k + b.toNat) := by
      intro b
      funext l
      simp only [regs, val_trimAll]
      obtain ⟨h1, h2, -⟩ := shlOp_spec k b cs
      exact congrFun (regs_update_of h1 h2) l
    refine ⟨fun G => ?_, fun y hy => ?_, ?_⟩
    · rw [Code.tsum_den_seq, Code.tsum_den_rnd, (hn _).1 (fun y => G (regs y)), (hn _).1 (fun y => G (regs y)),
        hsh, hsh]
    · rw [Code.den] at hy
      obtain ⟨x, hx, hxy⟩ := ACode.dist_bind_ne hy
      rw [(hn x).1.dist_ne hxy]
      exact trimAll_nf x
    · rw [Code.cost_den_seq, Code.cost_den_rnd]
      have hlen := length_eq_wd cs hcs
      have hb : ∀ b, ((shlOp k b).apply cs).length ≤ cs.length + 1 := by
        intro b; rw [(shlOp_spec k b cs).2.2]; split_ifs <;> omega
      calc (cs.length + 2 : ℝ≥0∞) + ∑' x, ((Code.rnd fun b => shlOp k b).den cs).dist x * (normalize.den x).cost 1
          ≤ (cs.length + 2 : ℝ≥0∞) + ∑' x, ((Code.rnd fun b => shlOp k b).den cs).dist x *
              (4 * ((cs.length + 1 : ℕ) + 1) ^ 2 : ℝ≥0∞) := by
            refine add_le_add le_rfl (tsum_le_supp _ _ _ fun x hx => ?_)
            refine (hn x).2.trans ?_
            rw [Code.den] at hx
            obtain ⟨u, -, hx⟩ := ACode.dist_bind_ne hx
            obtain ⟨b, -, hx⟩ := ACode.dist_bind_ne hx
            have : x = (shlOp k b).apply cs := by by_contra hne; exact hx (dist_pure_ne (Ne.symm hne))
            rw [this]
            have := hb b
            dsimp only
            gcongr
        _ = (cs.length + 2 : ℝ≥0∞) + (4 * ((cs.length + 1 : ℕ) + 1) ^ 2 : ℝ≥0∞) := by
            rw [Code.tsum_den_rnd, ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
        _ ≤ coinK (regs cs) := by
            rw [coinK, stepK, ← hlen]
            have : ((cs.length + 2) + 4 * ((cs.length + 1) + 1) ^ 2 : ℕ) = (cs.length + 1) + 4 * (cs.length + 2) ^ 2 + 1 := by
              ring
            rw [← this]
            push_cast
            exact le_rfl

end

end RM

end RegularSampling
