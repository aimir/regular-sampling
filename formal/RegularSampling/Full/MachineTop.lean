/-
  M5, top level: the coin machine of SAR-FULL from a value-stack (VM) program.

  `node_leaf`: for supported parameters satisfying the exactness conditions, a random LOOP program implementing one
  attempt step (`attemptBody`) at every node the process visits, on the node's encoding (`NodeSpec`), assembled from
  the part leaves of `Full/NodeLeaves` (classification, BASE, FB-fallback, hand-off, formula nodes). `rs_sampler` builds the whole program around it (`topProg`: parsing, the attempt and
  sampler loops, the output phase) and shows that its meaning simulates `Θ.sampler n d` with polynomial overhead and
  polynomially bounded results (`top_sim`). `vm_sampler` turns it into an N-level program on the assembly's initial
  valuation (`RM.vmProg_sim`), and `exists_machine` derives the coin machine with `RM.vm_machineN` (input and output
  phases, compilation, Turing-machine bound). The overhead is polynomial in the input length `n + d`.
-/
import RegularSampling.Full.Leaves
import RegularSampling.Full.RSTopMain
import RegularSampling.Full.NodeLeaves
import RegularSampling.Machine.RM.NAssemble
import RegularSampling.Machine.RM.NBridge

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM Polynomial

/-! ### The phase costs as polynomials -/

/-- `skW` as a polynomial. -/
noncomputable def skWP : Polynomial ℕ := (X + 1) + 4 * (X + 2) ^ 2

theorem skWP_eval (W : ℕ) : skWP.eval W = skW W := by simp [skWP, skW]

/-- `RM.U` as a polynomial. -/
noncomputable def UP : Polynomial ℕ := 4 * skWP.comp (2 * X + 4)

theorem UP_eval (T : ℕ) : UP.eval T = RM.U T := by simp [UP, RM.U, skWP_eval]

/-- `Kin` as a polynomial. -/
noncomputable def KinP : Polynomial ℕ :=
  4 * (X + 1) ^ 2 + (2 * X + 1) * (4 * skWP.comp (2 * X + 2)) + skWP.comp (2 * X) + (5 * X + 1) * UP.comp (6 * X + 2)

theorem KinP_eval (m : ℕ) : KinP.eval m = Kin m := by simp [KinP, Kin, skWP_eval, UP_eval]

/-- `Kfin` as a polynomial. -/
noncomputable def KfinP : Polynomial ℕ :=
  (5 * X + 1) * UP.comp (6 * X + 1) + (2 * (12 * X + 2) + 1) * (4 * skWP.comp (12 * X + 3))

theorem KfinP_eval (m : ℕ) : KfinP.eval m = Kfin m := by simp [KfinP, Kfin, skWP_eval, UP_eval]

/-- `Lfin` as a polynomial. -/
noncomputable def LfinP : Polynomial ℕ := 12 * X + 2

theorem LfinP_eval (m : ℕ) : LfinP.eval m = Lfin m := by simp [LfinP, Lfin]

/-- `W` as a polynomial. -/
noncomputable def WP : Polynomial ℕ := 40 * (X + 1) * UP.comp (41 * (X + 1))

theorem WP_eval (V : ℕ) : WP.eval V = W V := by simp [WP, W, UP_eval]

/-- `Kprep k` as a polynomial. -/
noncomputable def KprepP (k : ℕ) : Polynomial ℕ := C (k + 3) * WP.comp (C (spB (prepL k)) * (X + 3))

theorem KprepP_eval (k m : ℕ) : (KprepP k).eval m = Kprep k m := by simp [KprepP, Kprep, WP_eval]

theorem length_inputCode (n d : ℕ) : (inputCode n d).length = n + d + 1 := by
  simp [inputCode]; ring

/-- `nA (k + 1)` as a polynomial. -/
noncomputable def nAP (k : ℕ) : Polynomial ℕ := (X + C (30 * (k + 4) + 2)) ^ 12

theorem nAP_eval (k B : ℕ) : (nAP k).eval B = nA (k + 1) B := by
  simp only [nAP, eval_pow, eval_add, eval_X, eval_C, nA]; ring_nf

/-- `opc k` as a polynomial. -/
noncomputable def opcP (k : ℕ) : Polynomial ℕ :=
  nAP k * (C (k + 1) * (X + 1) + 1) ^ 2 * WP.comp (nAP k * (C (k + 1) * (X + 1) + 1))

theorem opcP_eval (k B : ℕ) : (opcP k).eval B = opc k B := by
  simp only [opcP, opc, nK, eval_mul, eval_pow, eval_add, eval_C, eval_X, eval_one, eval_comp, nAP_eval, WP_eval]

theorem opc_mono {k B B' : ℕ} (h : B ≤ B') : opc k B ≤ opc k B' :=
  nK_mono (nA_le_of h) (Nat.mul_le_mul_left _ (by omega))

/-- **The node body** (M5.5): for supported parameters satisfying the exactness conditions, a random LOOP program
over the 14 top registers and `w` scratch registers that implements one attempt step at every node the process visits
(with `U > 0`), from the node's encoding to the child's or the attempt's exit encoding, with overhead polynomial in `n`
(`NodeSpec`). Assembled from the five part leaves of `Full/NodeLeaves` by `nodeSpec_of_parts`. -/
theorem node_leaf : ∃ e : ℕ, ∀ Θ : FullParams, Θ.Supported → Θ.ExactAll →
    ∃ (w : ℕ) (NB : RS (14 + w)), ∀ k, ∃ K : Polynomial ℕ, Θ.NodeSpec e w NB k K := by
  refine ⟨60, fun Θ hΘ hex => ?_⟩
  obtain ⟨w₁, h₁⟩ := cls_leaf Θ hΘ
  obtain ⟨w₂, h₂⟩ := base_leaf Θ hΘ hex 60 le_rfl
  obtain ⟨w₃, h₃⟩ := fb_leaf Θ hΘ hex 60 le_rfl
  obtain ⟨w₄, h₄⟩ := handoff_leaf Θ hΘ hex 60 le_rfl
  obtain ⟨w₅, h₅⟩ := formula_leaf Θ hΘ hex 60 le_rfl
  obtain ⟨w, hw⟩ : ∃ w, w = max w₁ (max w₂ (max w₃ (max w₄ w₅))) := ⟨_, rfl⟩
  obtain ⟨cls, S, B, hcls⟩ := h₁ w (by omega)
  obtain ⟨BR, hB⟩ := h₂ w (by omega)
  obtain ⟨FR, hF⟩ := h₃ w (by omega)
  obtain ⟨HR, hH⟩ := h₄ w (by omega)
  obtain ⟨SR, hS⟩ := h₅ w (by omega)
  refine ⟨w + 1, nodeBody w cls BR FR HR SR, fun k => ?_⟩
  obtain ⟨KB, hKB⟩ := hB k
  obtain ⟨KF, hKF⟩ := hF k
  obtain ⟨KH, hKH⟩ := hH k
  obtain ⟨KS, hKS⟩ := hS k
  refine ⟨KB + KF + KH + KS + C 24 * (opcP k).comp (X ^ 2 + C 7) + S * (opcP k).comp (X ^ 2 + C 2 + B),
    fun n d hd hne c hc v hv hU => ?_⟩
  have h := nodeSpec_of_parts w Θ 60 k cls S B hcls BR FR HR SR KB KF KH KS hKB hKF hKH hKS n d hd hne c hc v hv hU
  refine h.mono (le_of_eq ?_)
  unfold KNode
  simp only [eval_add, eval_mul, eval_C, eval_comp, eval_pow, eval_X, opcP_eval, sq]

/-- Polynomials over `ℕ` are monotone. -/
theorem natPoly_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; exact Nat.add_le_add hp hq
  | monomial m c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left h m)

/-- **The sampler as a random LOOP program** (M5.5): for supported parameters satisfying the exactness conditions,
one random LOOP program `p` over `a` variables whose meaning, started with the input number in variable `i₀`,
simulates SAR-FULL (variable `o` at exit holds the adjacency matrix, row-major), with overhead polynomial in `n + d`,
and whose variables at exit have polynomially many bits. Built around `node_leaf` (`top_sim`). -/
theorem rs_sampler : ∃ e : ℕ, ∀ Θ : FullParams, Θ.Supported → Θ.ExactAll →
    ∃ (a : ℕ) (p : RS a) (i₀ o : Fin a) (K M : Polynomial ℕ), ∀ n d, (regAdj n d).Nonempty →
      Sim (p.den (a + p.depth) 0 (initVars i₀ (bitsVal (inputCode n d)))) (fun σ => outOf n [Nat.bits (σ o)])
        (Θ.sampler n d) ((K.eval (n + d) : ℕ) : ℝ≥0∞) e ∧
      ∀ σ, (p.den (a + p.depth) 0 (initVars i₀ (bitsVal (inputCode n d)))).dist σ ≠ 0 → msz σ ≤ M.eval (n + d) := by
  obtain ⟨e, hleaf⟩ := node_leaf
  refine ⟨e, fun Θ hΘ hex => ?_⟩
  obtain ⟨w, NB, hNB⟩ := hleaf Θ hΘ hex
  set k := 14 + w + (topProg w NB).depth with hk
  obtain ⟨K, hK⟩ := hNB k
  refine ⟨14 + w, topProg w NB, tR w 4, tR w 4,
    C 4 * K + C 40 * (opcP k).comp (X ^ 2 + 1) + C 30 * (opcP k).comp (X ^ 2 + 2) +
      (C 54 * X ^ 2 + C 60) * (opcP k).comp (C 2 * X ^ 2 + C 10) + (X + C 4) * (C 45 * (opcP k).comp (X + C 7)),
    X ^ 2 + 1, fun n d hne => ?_⟩
  obtain ⟨hsim, hsz⟩ := top_sim w Θ e NB k K hK hex n d hne
  have hn : n ≤ n + d := Nat.le_add_right n d
  refine ⟨hsim.mono (Nat.cast_le.2 ?_), fun σ hσ => (hsz σ hσ).trans ?_⟩
  · have h1 : K.eval n ≤ K.eval (n + d) := natPoly_mono K hn
    have h2 : opc k (n * n + 1) ≤ opc k ((n + d) ^ 2 + 1) := opc_mono (by nlinarith)
    have h3 : opc k (n * n + 2) ≤ opc k ((n + d) ^ 2 + 2) := opc_mono (by nlinarith)
    have h4 : opc k (2 * (n * n) + 10) ≤ opc k (2 * (n + d) ^ 2 + 10) := opc_mono (by nlinarith)
    have h5 : 54 * (n * n) + 60 ≤ 54 * (n + d) ^ 2 + 60 := by nlinarith
    simp only [eval_add, eval_mul, eval_C, eval_comp, eval_X, eval_pow, eval_one, eval_ofNat, opcP_eval]
    unfold KSamp KAtt
    have h6 := Nat.mul_le_mul h5 h4
    have h7 : 2 * (2 * K.eval n + 20 * opc k (n * n + 1)) + 30 * opc k (n * n + 2) +
        (54 * (n * n) + 60) * opc k (2 * (n * n) + 10) + (n + d + 4) * (45 * opc k (n + d + 7)) ≤
        4 * K.eval (n + d) + 40 * opc k ((n + d) ^ 2 + 1) + 30 * opc k ((n + d) ^ 2 + 2) +
          (54 * (n + d) ^ 2 + 60) * opc k (2 * (n + d) ^ 2 + 10) + (n + d + 4) * (45 * opc k (n + d + 7)) := by
      have e : 2 * (2 * K.eval n + 20 * opc k (n * n + 1)) = 4 * K.eval n + 40 * opc k (n * n + 1) := by ring
      rw [e]
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (by omega) (by omega)) (by omega)) h6)
        le_rfl
    exact h7
  · simp only [eval_add, eval_pow, eval_X, eval_one]; nlinarith

/-- **The VM sampler**: for supported parameters, a program over `k + 1` natural-number variables that, started
from the input number in variable 0, simulates SAR-FULL (variable 0 at exit holds the adjacency matrix), with
polynomial overhead (in `n + d`) and polynomially bounded results. Derived from `rs_sampler` by `vmProg_sim`. -/
theorem vm_sampler : ∃ e : ℕ, ∀ Θ : FullParams, Θ.Supported → Θ.ExactAll → ∃ (k : ℕ) (B : NCode (k + 1)) (K V : Polynomial ℕ),
    ∀ n d, (regAdj n d).Nonempty →
      Sim (B.aden (nInit k (bitsVal (inputCode n d)))) (outN n) (Θ.sampler n d) ((K.eval (n + d) : ℕ) : ℝ≥0∞) e ∧
      ∀ ν, (B.aden (nInit k (bitsVal (inputCode n d)))).dist ν ≠ 0 → nsz ν ≤ V.eval (n + d) := by
  obtain ⟨e, h⟩ := rs_sampler
  refine ⟨e, fun Θ hΘ hex => ?_⟩
  obtain ⟨a, p, i₀, o, K, M, hp⟩ := h Θ hΘ hex
  refine ⟨a + p.depth, vmProg p i₀ o, C 2 * (opcP (a + p.depth)).comp (X + 1) + (opcP (a + p.depth)).comp M + K,
    C (a + p.depth + 1) * (M + 1), fun n d hne => ?_⟩
  obtain ⟨hsim, hsz⟩ := hp n d hne
  obtain ⟨hs, hv⟩ := vmProg_sim p i₀ o (fun x => outOf n [Nat.bits x]) _ (Θ.sampler n d) _ e (M.eval (n + d)) hsim hsz
  refine ⟨hs.mono ?_, fun ν hν => ?_⟩
  · have h1 : opc (a + p.depth) (max (Nat.size (bitsVal (inputCode n d))) 1) ≤ opc (a + p.depth) (n + d + 1) :=
      opc_mono (max_le ((size_bitsVal_le _).trans (by rw [length_inputCode])) (by omega))
    simp only [eval_add, eval_mul, eval_C, eval_comp, eval_X, eval_one, opcP_eval]
    push_cast
    gcongr
  · simpa only [eval_mul, eval_C, eval_add, eval_one] using hv ν hν

/-- **Implementation**, with overhead polynomial in the input length: one coin machine per supported parameter
choice, with a polynomial-time transition map, realizing SAR-FULL's output distribution. -/
theorem exists_machine : ∃ e : ℕ, ∀ Θ : FullParams, Θ.Supported → Θ.ExactAll → ∃ (M : CoinMachine) (T S k : Polynomial ℕ),
    Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength M.step encBits encBits
      (fun ℓ => T.eval ℓ) (fun ℓ => S.eval ℓ) ∧
    ∀ n d, (regAdj n d).Nonempty →
      Realizes M (inputCode n d) n (Θ.sampler n d) (fun ℓ => T.eval (ℓ + 1) + 1) e
        ((k.eval (n + d) : ℕ) : ℝ≥0∞) := by
  obtain ⟨e, hvm⟩ := vm_sampler
  refine ⟨e, fun Θ hΘ hex => ?_⟩
  obtain ⟨k, B, K, V, hB⟩ := hvm Θ hΘ hex
  obtain ⟨M, T, κ, hT, hM⟩ := vm_machineN B
  set Q : Polynomial ℕ := X + 2 + KinP.comp (X + 1) + (KprepP k).comp (X + 1) + KfinP.comp V + LfinP.comp V + 1
  refine ⟨M, T, 0, Polynomial.C κ * (Q + K), hT, fun n d hne => ?_⟩
  obtain ⟨hsim, hsize⟩ := hB n d hne
  have h := hM (inputCode n d) n (Θ.sampler n d) _ e (V.eval (n + d)) (fun b => marker_inputCode b n d) hsim hsize
  have hk : ((((Polynomial.C κ * (Q + K)).eval (n + d)) : ℕ) : ℝ≥0∞) =
      κ * ((((inputCode n d).length + 1 + Kin (inputCode n d).length + Kprep k (inputCode n d).length +
        Kfin (V.eval (n + d)) + Lfin (V.eval (n + d)) + 1 : ℕ) : ℝ≥0∞) + ((K.eval (n + d) : ℕ) : ℝ≥0∞)) := by
    simp only [Q, eval_mul, eval_C, eval_add, eval_comp, eval_X, eval_one, eval_ofNat, KinP_eval, KfinP_eval,
      LfinP_eval, KprepP_eval, length_inputCode]
    push_cast; ring
  rw [hk]
  exact h

end FullParams

end RegularSampling
