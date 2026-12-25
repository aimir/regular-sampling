/-
  M5, top level: the machine's loops around a node body.

  The machine keeps 14 top registers (`topR`: `n, d`, the node's exposed set `E` and decided entries `A` as bit
  strings, the output, the inner flag `r`, the outer flag `f`, the complement flag `c`, six temporaries) followed by
  `w` scratch registers of the node body, zero between steps. A node body `NB` implementing one attempt step
  (`attemptBody`) at every node the process visits (`NodeSpec`) gives the attempt as a loop on `r`
  (`attempt_impl`), and the sampler as a loop on `f` around it (`sampler_impl`).
-/
import RegularSampling.Full.RSTopFacts
import RegularSampling.Machine.RM.NodeData
import RegularSampling.Machine.RM.RSSarbf

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

/-- The top registers: `n, d`, the node `E, A`, the output, the inner and outer loop flags, the complement flag, six temporaries. -/
def topR (n d E A o r f c x8 x9 x10 x11 x12 x13 : ℕ) : Fin 14 → ℕ := ![n, d, E, A, o, r, f, c, x8, x9, x10, x11, x12, x13]

section topRLemmas
variable (n d E A o r f c x8 x9 x10 x11 x12 x13 v : ℕ)
@[simp] theorem topR_0 : topR n d E A o r f c x8 x9 x10 x11 x12 x13 0 = n := rfl
@[simp] theorem topR_1 : topR n d E A o r f c x8 x9 x10 x11 x12 x13 1 = d := rfl
@[simp] theorem topR_2 : topR n d E A o r f c x8 x9 x10 x11 x12 x13 2 = E := rfl
@[simp] theorem topR_3 : topR n d E A o r f c x8 x9 x10 x11 x12 x13 3 = A := rfl
@[simp] theorem topR_4 : topR n d E A o r f c x8 x9 x10 x11 x12 x13 4 = o := rfl
@[simp] theorem topR_5 : topR n d E A o r f c x8 x9 x10 x11 x12 x13 5 = r := rfl
@[simp] theorem topR_6 : topR n d E A o r f c x8 x9 x10 x11 x12 x13 6 = f := rfl
@[simp] theorem topR_7 : topR n d E A o r f c x8 x9 x10 x11 x12 x13 7 = c := rfl
@[simp] theorem topR_8 : topR n d E A o r f c x8 x9 x10 x11 x12 x13 8 = x8 := rfl
@[simp] theorem topR_9 : topR n d E A o r f c x8 x9 x10 x11 x12 x13 9 = x9 := rfl
@[simp] theorem topR_10 : topR n d E A o r f c x8 x9 x10 x11 x12 x13 10 = x10 := rfl
@[simp] theorem topR_11 : topR n d E A o r f c x8 x9 x10 x11 x12 x13 11 = x11 := rfl
@[simp] theorem topR_12 : topR n d E A o r f c x8 x9 x10 x11 x12 x13 12 = x12 := rfl
@[simp] theorem topR_13 : topR n d E A o r f c x8 x9 x10 x11 x12 x13 13 = x13 := rfl
@[simp] theorem topR_u0 : Function.update (topR n d E A o r f c x8 x9 x10 x11 x12 x13) 0 v = topR v d E A o r f c x8 x9 x10 x11 x12 x13 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem topR_u1 : Function.update (topR n d E A o r f c x8 x9 x10 x11 x12 x13) 1 v = topR n v E A o r f c x8 x9 x10 x11 x12 x13 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem topR_u2 : Function.update (topR n d E A o r f c x8 x9 x10 x11 x12 x13) 2 v = topR n d v A o r f c x8 x9 x10 x11 x12 x13 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem topR_u3 : Function.update (topR n d E A o r f c x8 x9 x10 x11 x12 x13) 3 v = topR n d E v o r f c x8 x9 x10 x11 x12 x13 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem topR_u4 : Function.update (topR n d E A o r f c x8 x9 x10 x11 x12 x13) 4 v = topR n d E A v r f c x8 x9 x10 x11 x12 x13 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem topR_u5 : Function.update (topR n d E A o r f c x8 x9 x10 x11 x12 x13) 5 v = topR n d E A o v f c x8 x9 x10 x11 x12 x13 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem topR_u6 : Function.update (topR n d E A o r f c x8 x9 x10 x11 x12 x13) 6 v = topR n d E A o r v c x8 x9 x10 x11 x12 x13 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem topR_u7 : Function.update (topR n d E A o r f c x8 x9 x10 x11 x12 x13) 7 v = topR n d E A o r f v x8 x9 x10 x11 x12 x13 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem topR_u8 : Function.update (topR n d E A o r f c x8 x9 x10 x11 x12 x13) 8 v = topR n d E A o r f c v x9 x10 x11 x12 x13 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem topR_u9 : Function.update (topR n d E A o r f c x8 x9 x10 x11 x12 x13) 9 v = topR n d E A o r f c x8 v x10 x11 x12 x13 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem topR_u10 : Function.update (topR n d E A o r f c x8 x9 x10 x11 x12 x13) 10 v = topR n d E A o r f c x8 x9 v x11 x12 x13 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem topR_u11 : Function.update (topR n d E A o r f c x8 x9 x10 x11 x12 x13) 11 v = topR n d E A o r f c x8 x9 x10 v x12 x13 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem topR_u12 : Function.update (topR n d E A o r f c x8 x9 x10 x11 x12 x13) 12 v = topR n d E A o r f c x8 x9 x10 x11 v x13 := by
  funext j; fin_cases j <;> rfl
@[simp] theorem topR_u13 : Function.update (topR n d E A o r f c x8 x9 x10 x11 x12 x13) 13 v = topR n d E A o r f c x8 x9 x10 x11 x12 v := by
  funext j; fin_cases j <;> rfl
end topRLemmas

/-! ### States -/

/-- The machine state with top registers `h` and zero scratch. -/
def topSt (w : ℕ) (h : Fin 14 → ℕ) : Fin (14 + w) → ℕ := Fin.append h 0

/-- The top registers. -/
abbrev tR (w : ℕ) (i : Fin 14) : Fin (14 + w) := Fin.castAdd w i

theorem topSt_tR (w : ℕ) (h : Fin 14 → ℕ) (i : Fin 14) : topSt w h (tR w i) = h i := by
  simp [topSt, tR]

/-- The state at a node `v` (complement flag `c`). -/
def nodeSt (w n d c : ℕ) (v : RegNode n) : Fin (14 + w) → ℕ :=
  topSt w (topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0)

/-- The state after an attempt: rejected (`f = 1`), or the graph in the output register (`f = 0`). -/
def exitSt (w n d c : ℕ) : Option (Fin n → Fin n → Bool) → Fin (14 + w) → ℕ
  | none => topSt w (topR n d 0 0 0 0 1 c 0 0 0 0 0 0)
  | some H => topSt w (topR n d 0 0 (encA H) 0 0 c 0 0 0 0 0 0)

/-- Decoding the bit strings. -/
def decE (n x : ℕ) : Finset (Fin n) := Finset.univ.filter fun i => (x / 2 ^ (i : ℕ)) % 2 = 1

def decA (n x : ℕ) : Fin n → Fin n → Bool := fun i j => decide ((x / 2 ^ ((i : ℕ) * n + j)) % 2 = 1)

theorem decE_encE {n : ℕ} (E : Finset (Fin n)) : decE n (encE E) = E := by
  ext i; simp only [decE, Finset.mem_filter, Finset.mem_univ, true_and, encE_bit]
  by_cases h : i ∈ E <;> simp [h]

theorem decA_encA {n : ℕ} (A : Fin n → Fin n → Bool) : decA n (encA A) = A := by
  funext i j; simp only [decA, encA_bit]; cases A i j <;> simp

def nodeDec (w n : ℕ) (σ : Fin (14 + w) → ℕ) : RegNode n := ⟨decE n (σ (tR w 2)), decA n (σ (tR w 3))⟩

def exitDec (w n : ℕ) (σ : Fin (14 + w) → ℕ) : Option (Fin n → Fin n → Bool) :=
  if σ (tR w 6) = 0 then some (decA n (σ (tR w 4))) else none

theorem nodeDec_nodeSt (w n d c : ℕ) (v : RegNode n) : nodeDec w n (nodeSt w n d c v) = v := by
  simp only [nodeDec, nodeSt, topSt_tR, topR_2, topR_3, decE_encE, decA_encA]

theorem exitDec_exitSt (w n d c : ℕ) (o : Option (Fin n → Fin n → Bool)) : exitDec w n (exitSt w n d c o) = o := by
  cases o <;> simp [exitDec, exitSt, topSt_tR, decA_encA]

/-- Bits of the top states. -/
theorem size_topSt_le (w : ℕ) (h : Fin 14 → ℕ) (B : ℕ) (hh : ∀ i, Nat.size (h i) ≤ B) :
    ∀ j, Nat.size (topSt w h j) ≤ B := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simpa [topSt] using hh i
  · simp [topSt]

theorem size_le_sq {n x : ℕ} (hx : x ≤ n) : Nat.size x ≤ n * n + 1 :=
  (Nat.size_le_size hx).trans ((Nat.size_le.2 Nat.lt_two_pow_self).trans (by nlinarith))

theorem size_one_le (x B : ℕ) (hx : x ≤ 1) : Nat.size x ≤ B + 1 :=
  (Nat.size_le_size hx).trans (by simp)

theorem size_encE_le {n : ℕ} (E : Finset (Fin n)) : Nat.size (encE E) ≤ n * n + 1 :=
  (Nat.size_le.2 (encE_lt E)).trans (by nlinarith)

theorem size_encA_le {n : ℕ} (A : Fin n → Fin n → Bool) : Nat.size (encA A) ≤ n * n + 1 :=
  (Nat.size_le.2 (encA_lt A)).trans (by omega)

theorem size_topR_le {n d E A o r f c x8 x9 x10 x11 x12 x13 B : ℕ} (h0 : Nat.size n ≤ B) (h1 : Nat.size d ≤ B)
    (h2 : Nat.size E ≤ B) (h3 : Nat.size A ≤ B) (h4 : Nat.size o ≤ B) (h5 : Nat.size r ≤ B) (h6 : Nat.size f ≤ B)
    (h7 : Nat.size c ≤ B) (h8 : Nat.size x8 ≤ B) (h9 : Nat.size x9 ≤ B) (h10 : Nat.size x10 ≤ B)
    (h11 : Nat.size x11 ≤ B) (h12 : Nat.size x12 ≤ B) (h13 : Nat.size x13 ≤ B) :
    ∀ i, Nat.size (topR n d E A o r f c x8 x9 x10 x11 x12 x13 i) ≤ B := by
  intro i; fin_cases i
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

theorem size_zero_le (B : ℕ) : Nat.size 0 ≤ B := by simp

theorem size_nodeSt_le (w n d c : ℕ) (hd : d ≤ n) (hc : c ≤ 1) (v : RegNode n) :
    ∀ j, Nat.size (nodeSt w n d c v j) ≤ n * n + 1 :=
  size_topSt_le w _ _ (size_topR_le (size_le_sq le_rfl) (size_le_sq hd) (size_encE_le _) (size_encA_le _)
    (size_zero_le _) (size_one_le _ _ le_rfl) (size_one_le _ _ le_rfl) (size_one_le _ _ hc) (size_zero_le _)
    (size_zero_le _) (size_zero_le _) (size_zero_le _) (size_zero_le _) (size_zero_le _))

theorem size_exitSt_le (w n d c : ℕ) (hd : d ≤ n) (hc : c ≤ 1) (o : Option (Fin n → Fin n → Bool)) :
    ∀ j, Nat.size (exitSt w n d c o j) ≤ n * n + 1 := by
  cases o with
  | none =>
    exact size_topSt_le w _ _ (size_topR_le (size_le_sq le_rfl) (size_le_sq hd) (size_zero_le _) (size_zero_le _)
      (size_zero_le _) (size_zero_le _) (size_one_le _ _ le_rfl) (size_one_le _ _ hc) (size_zero_le _)
      (size_zero_le _) (size_zero_le _) (size_zero_le _) (size_zero_le _) (size_zero_le _))
  | some H =>
    exact size_topSt_le w _ _ (size_topR_le (size_le_sq le_rfl) (size_le_sq hd) (size_zero_le _) (size_zero_le _)
      (size_encA_le _) (size_zero_le _) (size_zero_le _) (size_one_le _ _ hc) (size_zero_le _)
      (size_zero_le _) (size_zero_le _) (size_zero_le _) (size_zero_le _) (size_zero_le _))

/-! ### The node specification -/

/-- **The node body's specification**: at every node the process visits (with `U > 0`), `NB` implements one attempt
step, from the node's state to the child's state or the attempt's exit state, with overhead `K(n)`. -/
def NodeSpec (Θ : FullParams) (e w : ℕ) (NB : RS (14 + w)) (k : ℕ) (K : Polynomial ℕ) : Prop :=
  ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty → ∀ c ≤ 1, ∀ v,
    Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → 0 < Θ.U n d v →
      Impl (NB.den k 0 (nodeSt w n d c v)) (attemptBody (Θ.programs n d) v)
        (Sum.elim (nodeSt w n d c) (exitSt w n d c)) ((K.eval n : ℕ) : ℝ≥0∞) e

/-- The exactness conditions at the visitable nodes (from `exists_params`). -/
def ExactAll (Θ : FullParams) : Prop :=
  ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty →
    ∀ v, Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → Θ.ExactConds n d v

/-! ### Generic helpers -/

section Helpers
variable {α β : Type} {e : ℕ}

/-- A trailing declared work on the implementing side, paid by a constant. -/
theorem Impl.add_work {p : Rand α} {q : Rand β} {F : β → α} {K K' : ℝ≥0∞} (h : Impl p q F K e) (W : α → ℕ)
    (hW : ∀ b, q.dist b ≠ 0 → (W (F b) : ℝ≥0∞) ≤ K') :
    Impl (Rand.bind p fun σ' => Rand.bind (Rand.work (W σ') 0) fun _ => Rand.pure σ') q F (K + K') e := by
  have h2 : Impl (Rand.bind p fun σ' => Rand.bind (Rand.work (W σ') 0) fun _ => Rand.pure σ')
      (Rand.bind q fun b => Rand.pure b) F (K + K') e := by
    refine Impl.bind h (k₂ := fun b => Rand.pure b) fun b hb => ?_
    refine Impl.det_point (a₀ := F b) (b₀ := b) (fun G => ?_) (fun G => tsum_rpure _ _) rfl ?_
    · rw [tsum_work, tsum_rpure]
    · rw [cost_work_pure]; exact hW b hb
  exact Impl.of_bind_pure (g := fun b => b) h2

end Helpers

/-! ### The attempt loop -/

section Attempt
variable (Θ : FullParams) (e w : ℕ) (NB : RS (14 + w)) (k : ℕ) (K : Polynomial ℕ)

/-- The attempt's constant. -/
def KAtt (n : ℕ) : ℕ := 2 * K.eval n + 20 * opc k (n * n + 1)

theorem bitsE_var_le (b : Fin (14 + w)) (σ : Fin (14 + w) → ℕ) (B : ℕ) (hB : 1 ≤ B) (hσ : ∀ j, Nat.size (σ j) ≤ B) :
    bitsE 0 (LE.var b) σ ≤ B := by
  unfold bitsE
  have := msz_le_of σ B hσ
  have h0 : (LE.var b : RM.LE (14 + w)).mb σ = 0 := rfl
  omega

theorem condC_var_le' (b : Fin (14 + w)) (σ : Fin (14 + w) → ℕ) (B : ℕ) (hB : 1 ≤ B)
    (hσ : ∀ j, Nat.size (σ j) ≤ B) : condC k 0 (LE.var b) σ ≤ 3 * opc k B := by
  unfold condC
  have := opc_mono' (k := k) (bitsE_var_le w b σ B hB hσ)
  have h1 : (LE.var b : RM.LE (14 + w)).steps = 1 := rfl
  rw [h1]; omega

/-- **The attempt on the machine**: the loop on `r` around the node body implements an attempt from the root. -/
theorem attempt_impl (hspec : Θ.NodeSpec e w NB k K) (hex : Θ.ExactAll) (n d : ℕ) (hd : 2 * d ≤ n - 1)
    (hne : (regAdj n d).Nonempty) (c : ℕ) (hc : c ≤ 1) :
    Impl ((RS.loop (.var (tR w 5)) NB).den k 0 (nodeSt w n d c (RegNode.root n)))
      (attempt (Θ.programs n d) (RegNode.root n)) (exitSt w n d c) (KAtt k K n) e := by
  classical
  have hS := Θ.exact_of_conds n d (hex n d hd hne)
  have hdn : d ≤ n := by omega
  have hB1 : 1 ≤ n * n + 1 := by omega
  have hroot : 0 < Θ.U n d (RegNode.root n) := hS.U_pos _ Visitable.root (by
    rw [show (Θ.tree n d).leaves (RegNode.root n) = regAdj n d from completions_root n d]; exact hne)
  have hcE : ∀ s : RegNode n, (LE.var (tR w 5) : RM.LE (14 + w)).eval (nodeSt w n d c s) ≠ 0 := fun s => by
    simp only [LE.eval, nodeSt, topSt_tR, topR_5]; omega
  have hcOut : ∀ o, (LE.var (tR w 5) : RM.LE (14 + w)).eval (exitSt w n d c o) = 0 := fun o => by
    cases o <;> simp only [LE.eval, exitSt, topSt_tR, topR_5]
  have hstep : ∀ s, (Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) s ∧ 0 < Θ.U n d s) →
      Impl (Rand.bind (NB.den k 0 (nodeSt w n d c s)) fun σ' =>
        Rand.bind (Rand.work (condC k 0 (LE.var (tR w 5)) σ') 0) fun _ => Rand.pure σ')
        (attemptBody (Θ.programs n d) s) (Sum.elim (nodeSt w n d c) (exitSt w n d c))
        (((K.eval n : ℕ) : ℝ≥0∞) + ((3 * opc k (n * n + 1) : ℕ) : ℝ≥0∞)) e := fun s hs =>
    Impl.add_work (hspec n d hd hne c hc s hs.1 hs.2) _ fun b _ => by
      rcases b with v' | o
      · exact_mod_cast condC_var_le' w k _ _ _ hB1 (size_nodeSt_le w n d c hdn hc v')
      · exact_mod_cast condC_var_le' w k _ _ _ hB1 (size_exitSt_le w n d c hdn hc o)
  have hov : ∀ s, (Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) s ∧ 0 < Θ.U n d s) →
      (2 * opc k (bitsE 0 (LE.var (tR w 5)) (nodeSt w n d c s)) : ℝ≥0∞) ≤
        ((2 * opc k (n * n + 1) : ℕ) : ℝ≥0∞) * ((attemptBody (Θ.programs n d) s).cost e + 1) := fun s _ => by
    have h1 : 2 * opc k (bitsE 0 (LE.var (tR w 5)) (nodeSt w n d c s)) ≤ 2 * opc k (n * n + 1) :=
      Nat.mul_le_mul_left 2 (opc_mono' (bitsE_var_le w _ _ _ hB1 (size_nodeSt_le w n d c hdn hc s)))
    have h2 : (2 * opc k (bitsE 0 (LE.var (tR w 5)) (nodeSt w n d c s)) : ℝ≥0∞) ≤
        ((2 * opc k (n * n + 1) : ℕ) : ℝ≥0∞) := by exact_mod_cast h1
    exact h2.trans (le_mul_of_one_le_right' le_add_self)
  have hovOut : ∀ o, (2 * opc k (bitsE 0 (LE.var (tR w 5)) (exitSt w n d c o)) : ℝ≥0∞) ≤
      ((2 * opc k (n * n + 1) : ℕ) : ℝ≥0∞) := fun o => by
    exact_mod_cast Nat.mul_le_mul_left 2 (opc_mono' (bitsE_var_le w _ _ _ hB1 (size_exitSt_le w n d c hdn hc o)))
  have hloop := RS.impl_loop_inv k 0 (LE.var (tR w 5)) NB (attemptBody (Θ.programs n d))
    (fun v => Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v ∧ 0 < Θ.U n d v)
    (fun s s' hs h => Θ.attemptBody_pres d hS hs.1 hs.2 h)
    (nodeSt w n d c) (exitSt w n d c) (nodeDec w n) (fun s _ => nodeDec_nodeSt w n d c s)
    (exitDec w n) (exitDec_exitSt w n d c) hcE hcOut _ _ _ hstep hov hovOut
    (fun s hs => Θ.attemptBody_cost_ge d hs.1 hs.2 e) (RegNode.root n) ⟨Visitable.root, hroot⟩
  have hw : ((condC k 0 (LE.var (tR w 5)) (nodeSt w n d c (RegNode.root n)) : ℕ) : ℝ≥0∞) ≤
      ((3 * opc k (n * n + 1) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast condC_var_le' w k _ _ _ hB1 (size_nodeSt_le w n d c hdn hc _)
  have h := Impl.work_left _ hloop hw
  have e0 : (RS.loop (.var (tR w 5)) NB).den k 0 (nodeSt w n d c (RegNode.root n)) =
      Rand.bind (Rand.work (condC k 0 (LE.var (tR w 5)) (nodeSt w n d c (RegNode.root n))) 0) fun _ =>
        Rand.iter (nodeSt w n d c (RegNode.root n)) (loopBodyD k 0 (LE.var (tR w 5)) (NB.den k 0)) := rfl
  rw [e0, attempt_eq]
  refine Impl.mono h ?_
  unfold KAtt
  push_cast
  generalize ((K.eval n : ℕ) : ℝ≥0∞) = x
  generalize ((opc k (n * n + 1) : ℕ) : ℝ≥0∞) = y
  ring_nf
  gcongr
  norm_num

end Attempt

/-! ### The sampler loop -/

section Sampler
variable (Θ : FullParams) (e w : ℕ) (NB : RS (14 + w)) (k : ℕ) (K : Polynomial ℕ)

/-- A leading `pure` on the implemented side. -/
theorem Impl.pure_bind_r {α β γ : Type} {p : Rand α} {a : β} {q : β → Rand γ} {F : γ → α} {K' : ℝ≥0∞}
    (h : Impl p (Rand.bind (Rand.pure a) q) F K' e) : Impl p (q a) F K' e := by
  refine ⟨fun G => by rw [h.1 G, tsum_bind, tsum_rpure], ?_⟩
  have := h.2
  rwa [cost_bind, cost_pure, zero_add, tsum_rpure] at this

/-- Start an attempt: `r := 1` (the root's state, as `encE ∅ = encA 0 = 0`). -/
def setRoot (w : ℕ) : LS (14 + w) := .assign (tR w 5) (.const 1)

/-- One round of the sampler loop: an attempt from the root. -/
def outerBody : RS (14 + w) := .seq (.det (setRoot w)) (.loop (.var (tR w 5)) NB)

/-- **The machine's sampler**: the loop on `f`. -/
def samplerRS : RS (14 + w) := .loop (.var (tR w 6)) (outerBody w NB)

theorem encE_empty (n : ℕ) : encE (∅ : Finset (Fin n)) = 0 := by simp [encE]

theorem encA_false (n : ℕ) : encA (fun _ _ : Fin n => false) = 0 := by simp [encA]

theorem setRoot_exec (n d c : ℕ) : (setRoot w).exec (exitSt w n d c none) = nodeSt w n d c (RegNode.root n) := by
  have h : nodeSt w n d c (RegNode.root n) = topSt w (topR n d 0 0 0 1 1 c 0 0 0 0 0 0) := by
    simp only [nodeSt, RegNode.root, encE_empty, encA_false]
  rw [h]
  simp only [setRoot, LS.exec, LE.eval, exitSt, topSt, tR]
  rw [update_append_castAdd, topR_u5]

/-- The sampler's constant. -/
def KSamp (n : ℕ) : ℕ := 2 * KAtt k K n + 30 * opc k (n * n + 2)

/-- **The sampler on the machine**: from the state of a rejected attempt, the loop on `f` implements SAR's
sampler, ending in the state of the accepted graph. -/
theorem sampler_impl (hspec : Θ.NodeSpec e w NB k K) (hex : Θ.ExactAll) (n d : ℕ) (hd : 2 * d ≤ n - 1)
    (hne : (regAdj n d).Nonempty) (c : ℕ) (hc : c ≤ 1) :
    Impl ((samplerRS w NB).den k 0 (exitSt w n d c none))
      (RegularSampling.sampler (Θ.programs n d) (RegNode.root n)) (fun H => exitSt w n d c (some H))
      (KSamp k K n) e := by
  classical
  have hS := Θ.exact_of_conds n d (hex n d hd hne)
  have hdn : d ≤ n := by omega
  have hB1 : 1 ≤ n * n + 2 := by omega
  have hsz : ∀ o j, Nat.size (exitSt w n d c o j) ≤ n * n + 2 := fun o j =>
    (size_exitSt_le w n d c hdn hc o j).trans (Nat.le_succ _)
  have hroot : 0 < Θ.U n d (RegNode.root n) := hS.U_pos _ Visitable.root (by
    rw [show (Θ.tree n d).leaves (RegNode.root n) = regAdj n d from completions_root n d]; exact hne)
  set body : Unit → Rand (Unit ⊕ (Fin n → Fin n → Bool)) := fun _ =>
    Rand.bind (attempt (Θ.programs n d) (RegNode.root n)) fun o =>
      Rand.pure (match o with | none => Sum.inl () | some a => Sum.inr a) with hbody
  have hatt := attempt_impl Θ e w NB k K hspec hex n d hd hne c hc
  -- one round: set the root, then the attempt
  have hround : Impl ((outerBody w NB).den k 0 (exitSt w n d c none))
      (attempt (Θ.programs n d) (RegNode.root n)) (exitSt w n d c)
      (((3 * opc k (n * n + 2) : ℕ) : ℝ≥0∞) + (KAtt k K n : ℝ≥0∞)) e := by
    have h1 : Impl ((RS.det (setRoot w)).den k 0 (exitSt w n d c none)) (Rand.pure ())
        (fun _ => nodeSt w n d c (RegNode.root n)) ((3 * opc k (n * n + 2) : ℕ) : ℝ≥0∞) e := by
      refine Impl.det_point (a₀ := nodeSt w n d c (RegNode.root n)) (b₀ := ()) (fun G => ?_)
        (fun G => tsum_rpure _ _) rfl ?_
      · show ∑' a, (Rand.bind (Rand.work _ 0) fun _ => Rand.pure ((setRoot w).exec _)).dist a * G a = _
        rw [tsum_work, tsum_rpure, setRoot_exec]
      · show (Rand.bind (Rand.work _ 0) fun _ => Rand.pure ((setRoot w).exec _)).cost 0 ≤ _
        rw [cost_work_pure]
        have hs : (setRoot w).steps (exitSt w n d c none) = 3 := rfl
        have hb := bitsS_le_of_straight (b₀ := 0) (setRoot w) (by simp [setRoot, LS.Straight])
          (exitSt w n d c none) (size_exitSt_le w n d c hdn hc none)
        have hbm : (setRoot w).bm (n * n + 1) = 1 := by simp [setRoot, LS.bm, LE.bm]
        rw [hbm] at hb
        have hb' : bitsS 0 (setRoot w) (exitSt w n d c none) ≤ n * n + 2 := by
          refine hb.trans ?_; simp only [Nat.zero_le, max_eq_right]; omega
        rw [hs]
        exact_mod_cast Nat.mul_le_mul_left 3 (opc_mono' hb')
    have h2 := Impl.bind h1 (k₂ := fun _ => attempt (Θ.programs n d) (RegNode.root n)) fun _ _ => hatt
    exact Impl.pure_bind_r e (a := ()) (q := fun _ => attempt (Θ.programs n d) (RegNode.root n)) h2
  have hstep : ∀ s : Unit, True →
      Impl (Rand.bind ((outerBody w NB).den k 0 (exitSt w n d c none)) fun σ' =>
        Rand.bind (Rand.work (condC k 0 (LE.var (tR w 6)) σ') 0) fun _ => Rand.pure σ')
        (body s) (Sum.elim (fun _ => exitSt w n d c none) (fun H => exitSt w n d c (some H)))
        ((((3 * opc k (n * n + 2) : ℕ) : ℝ≥0∞) + (KAtt k K n : ℝ≥0∞)) + ((3 * opc k (n * n + 2) : ℕ) : ℝ≥0∞)) e := by
    intro s _
    have h3 : Impl ((outerBody w NB).den k 0 (exitSt w n d c none)) (attempt (Θ.programs n d) (RegNode.root n))
        (Sum.elim (fun _ => exitSt w n d c none) (fun H => exitSt w n d c (some H)) ∘
          (fun o => match o with | none => Sum.inl () | some a => Sum.inr a))
        (((3 * opc k (n * n + 2) : ℕ) : ℝ≥0∞) + (KAtt k K n : ℝ≥0∞)) e := by
      have hF : (Sum.elim (fun _ => exitSt w n d c none) (fun H => exitSt w n d c (some H)) ∘
          (fun o : Option (Fin n → Fin n → Bool) => match o with | none => Sum.inl () | some a => Sum.inr a)) =
          exitSt w n d c := by
        funext o; cases o <;> rfl
      rw [hF]; exact hround
    have h4 := Impl.to_bind_pure h3
    exact Impl.add_work h4 _ fun b _ => by
      rcases b with u | H
      · exact_mod_cast condC_var_le' w k _ _ _ hB1 (hsz none)
      · exact_mod_cast condC_var_le' w k _ _ _ hB1 (hsz (some H))
  have hloop := RS.impl_loop_inv k 0 (LE.var (tR w 6)) (outerBody w NB) body (fun _ => True)
    (fun _ _ _ _ => trivial) (fun _ => exitSt w n d c none) (fun H => exitSt w n d c (some H)) (fun _ => ())
    (fun _ _ => rfl) (fun σ => decA n (σ (tR w 4))) (fun H => by simp only [exitSt, topSt_tR, topR_4, decA_encA])
    (fun _ => by simp only [LE.eval, exitSt, topSt_tR, topR_6]; omega)
    (fun H => by simp only [LE.eval, exitSt, topSt_tR, topR_6]) _
    ((2 * opc k (n * n + 2) : ℕ) : ℝ≥0∞) ((2 * opc k (n * n + 2) : ℕ) : ℝ≥0∞) hstep
    (fun s _ => by
      have h1 : 2 * opc k (bitsE 0 (LE.var (tR w 6)) (exitSt w n d c none)) ≤ 2 * opc k (n * n + 2) :=
        Nat.mul_le_mul_left 2 (opc_mono' (bitsE_var_le w _ _ _ hB1 (hsz none)))
      have h2 : (2 * opc k (bitsE 0 (LE.var (tR w 6)) (exitSt w n d c none)) : ℝ≥0∞) ≤
          ((2 * opc k (n * n + 2) : ℕ) : ℝ≥0∞) := by exact_mod_cast h1
      exact h2.trans (le_mul_of_one_le_right' le_add_self))
    (fun H => by
      exact_mod_cast Nat.mul_le_mul_left 2
        (opc_mono' (bitsE_var_le w _ _ _ hB1 (hsz (some H)))))
    (fun s _ => by
      rw [hbody, cost_bind]
      refine le_trans ?_ le_self_add
      exact (Θ.attemptBody_cost_ge d Visitable.root hroot e).trans (cost_iter_ge e _ _)) () trivial
  have hw : ((condC k 0 (LE.var (tR w 6)) (exitSt w n d c none) : ℕ) : ℝ≥0∞) ≤
      ((3 * opc k (n * n + 2) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast condC_var_le' w k _ _ _ hB1 (hsz none)
  have h := Impl.work_left _ hloop hw
  have e0 : (samplerRS w NB).den k 0 (exitSt w n d c none) =
      Rand.bind (Rand.work (condC k 0 (LE.var (tR w 6)) (exitSt w n d c none)) 0) fun _ =>
        Rand.iter (exitSt w n d c none) (loopBodyD k 0 (LE.var (tR w 6)) ((outerBody w NB).den k 0)) := rfl
  have hsamp : RegularSampling.sampler (Θ.programs n d) (RegNode.root n) = Rand.iter () body := by
    rw [hbody]; unfold RegularSampling.sampler Rand.loop
    congr 1; funext x; congr 1; funext o; cases o <;> rfl
  rw [e0, hsamp]
  refine Impl.mono h ?_
  unfold KSamp
  push_cast
  have hy : (opc k (n * n + 1) : ℝ≥0∞) ≤ (opc k (n * n + 2) : ℝ≥0∞) := by exact_mod_cast opc_mono' (by omega)
  generalize ((KAtt k K n : ℕ) : ℝ≥0∞) = x
  generalize ((opc k (n * n + 2) : ℕ) : ℝ≥0∞) = y at hy ⊢
  ring_nf
  gcongr
  norm_num

end Sampler

end

end FullParams

end RegularSampling
