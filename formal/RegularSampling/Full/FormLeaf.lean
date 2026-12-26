/-
  M5, formula nodes: the formula leaf from its parts.

  * `formula_node_facts`: at a visitable formula node (supported parameters), the node is consistent, has `m ≥ 4`
    residual vertices, and its residual sequence is `C`-tame with `C = 2 C₁(ε, K) + 2` (V.3 (i));
  * `KSbN`: a natural-number bound for the SAR-BF step's constant, monotone in its arguments.
-/
import RegularSampling.Full.FormPart
import RegularSampling.Full.FormulaNode
import RegularSampling.Full.NodeBound
import RegularSampling.Full.FBCostPoly

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand

noncomputable section

variable (Θ : FullParams)

/-! ### Formula nodes -/

/-- The tameness constant of formula nodes. -/
def formC (Θ : FullParams) : ℝ := 2 * tameC1 Θ.ε Θ.K + 2

/-- **Formula nodes** (supported parameters): consistent, `m ≥ 4`, and `formC`-tame. -/
theorem formula_node_facts (hΘ : Θ.Supported) {n d : ℕ} (h2 : 2 * d ≤ n - 1) (hne : (regAdj n d).Nonempty)
    {v : RegNode n} (hvis : Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v)
    (hform : (Θ.nodeType d v).isFormula = true) :
    v.Consistent d ∧ 4 ≤ v.m ∧ IM.Tame Θ.formC (resSeq d v) := by
  obtain ⟨hD, -, -, -, -, -, -, h64, hXm⟩ := hΘ
  have hv := Θ.visitable_consistent d hvis
  obtain ⟨G, hG⟩ := hne
  have hnd : Even (n * d) := RowDom.even_nd hG
  obtain ⟨hm0, -⟩ := Rare.formula_facts Θ d hform
  have hm1 : Θ.m₁ < v.m := lt_of_le_of_lt (le_max_left _ _) hm0
  have hε : (0 : ℝ) < Θ.ε := by exact_mod_cast hD.ε_pos
  have hη : (0 : ℝ) < Θ.ηZ := by exact_mod_cast hD.ηZ_pos
  have hK : (2 : ℝ) ≤ Θ.K := by exact_mod_cast hD.K_ge
  have hB : (0 : ℝ) < Θ.B := by exact_mod_cast hD.B_pos
  have hm64 : 64 / (Θ.ε : ℝ) + 2 ≤ v.m := h64.trans (by exact_mod_cast hm1.le)
  have hX : 2 / (Θ.ηZ : ℝ) + 4 * (2 + 4 * (Θ.K : ℝ)) / Θ.ε + 1 ≤ 6 * (Θ.B : ℝ) * (v.m : ℝ) ^ ((1 : ℝ) / 8) :=
    ExactDesign.rpow_eighth_ge (by positivity) hB (hXm.trans (by exact_mod_cast hm1.le))
  obtain ⟨hII, -⟩ := FormulaNode.formula_IIone Θ hD h2 hnd hv hform hm64 hX
  have h3 : 3 ≤ Θ.m0 n := le_trans (by omega) (le_max_right _ _)
  exact ⟨hv, by omega, hII.2.1⟩

/-! ### The SAR-BF constant as a natural number -/

def KWQN (k b m : ℕ) : ℕ := KR k (max b m) * ((2 * m + 5) ^ 53 * 2 ^ 106)

def KWTN (k b m : ℕ) : ℕ := KR k (max b m) * (KWG + (2 * m + 5) ^ 53 * 2 ^ 106 * (6 + 83 * (1 + 2 ^ 53 * TE 53)))

def KWalkN (Kb cb k b m : ℕ) : ℕ :=
  2 * (2 * Kb * ((b + 1) ^ cb * 2 ^ cb) + KWTN k b m + 2 * KWQN k b m + 2 * KWQN k b m * (1 + 2 ^ 53 * TE 53)) +
    3 * KWQN k b m

def KHuberN (Kb cb k b m : ℕ) : ℕ :=
  3 * (KWalkN Kb cb k b m + KPN k b m + KPS k b m + 2 * KP0 k b m + 5 * 3 ^ 53 * KR k (max b m) +
    5 * opc k (max (max b m) 2)) + 1500 * 129 ^ 53 * KR k (max b m)

def KAccN (Kq Kc k B : ℕ) : ℕ := 2 * (Kq + (Kc + 20 * opc k B) + 5 * opc k B + 5 * opc k B) + 20 * opc k B

/-- The SAR-BF step's constant, as a natural number. -/
def KSbN (Kq Kc KqA KcA cq cc cqA ccA k b m LI : ℕ) : ℕ :=
  KHuberN (Kq + Kc + 3 * KR k (max m LI + 2)) (max (max cq cc) 53) k b m +
    (KAccN (KqA * (max b 1 + 1) ^ cqA) (KcA * (max b 1 + 1) ^ ccA) k (max (max b 1) (max m LI + 2)) +
      10 * opc k (max b (m + 2)))

@[gcongr] theorem opc_le_opc {k B B' : ℕ} (h : B ≤ B') : opc k B ≤ opc k B' := opc_mono' h

theorem halfSum_le_TE (e : ℕ) : halfSum e ≤ (TE e : ℝ≥0∞) := tsum_le_TE e

theorem KSb_le (Kq Kc KqA KcA cq cc cqA ccA k b m LI : ℕ) :
    KSb (Kq : ℝ≥0∞) (Kc : ℝ≥0∞) (KqA : ℝ≥0∞) (KcA : ℝ≥0∞) cq cc cqA ccA k b m LI ≤
      (KSbN Kq Kc KqA KcA cq cc cqA ccA k b m LI : ℝ≥0∞) := by
  have hT := halfSum_le_TE 53
  unfold KSb KSbN KHuber KHuberN KHL KPhase KWalk KWalkN KWQ KWQN KWT KWTN KAcc KAccN
  push_cast
  gcongr
  all_goals norm_num

theorem KSbN_mono {Kq Kc KqA KcA Kq' Kc' KqA' KcA' cq cc cqA ccA k b m LI b' m' LI' : ℕ} (h1 : Kq ≤ Kq')
    (h2 : Kc ≤ Kc') (h3 : KqA ≤ KqA') (h4 : KcA ≤ KcA') (hb : b ≤ b') (hm : m ≤ m') (hL : LI ≤ LI') :
    KSbN Kq Kc KqA KcA cq cc cqA ccA k b m LI ≤ KSbN Kq' Kc' KqA' KcA' cq cc cqA ccA k b' m' LI' := by
  unfold KSbN KHuberN KWalkN KWQN KWTN KAccN KPN KPS KP0
  gcongr

/-! ### Zero extension into the node body's registers -/

section Ext

variable {X : ℕ} (w : ℕ) (hw : NF X ≤ 14 + (w + 1))

/-- The inclusion of the formula part's registers. -/
def embF : Fin (NF X) → Fin (14 + (w + 1)) := Fin.castLE hw

theorem embF_inj : Function.Injective (embF w hw) := Fin.castLE_injective _

/-- Extension by zero registers. -/
def extF (σ : Fin (NF X) → ℕ) : Fin (14 + (w + 1)) → ℕ := fun j => if h : j.val < NF X then σ ⟨j.val, h⟩ else 0

theorem extF_emb (σ : Fin (NF X) → ℕ) (i : Fin (NF X)) : extF w σ (embF w hw i) = σ i := by
  unfold extF embF; simp [i.2]

theorem extF_comp (σ : Fin (NF X) → ℕ) : extF w σ ∘ embF w hw = σ := funext (extF_emb w hw σ)

theorem extF_off (σ : Fin (NF X) → ℕ) {j : Fin (14 + (w + 1))} (hj : ∀ i, embF w hw i ≠ j) : extF w σ j = 0 := by
  unfold extF
  rw [dif_neg]
  intro h
  exact hj ⟨j.val, h⟩ (Fin.ext rfl)

theorem merge_embF (σ σ' : Fin (NF X) → ℕ) : merge (embF w hw) (extF w σ) σ' = extF w σ' :=
  merge_eq_of (embF_inj w hw) _ _ _ (fun i => extF_emb w hw σ' i)
    (fun j hj => by rw [extF_off w hw σ' hj, extF_off w hw σ hj])

theorem mszOut_embF (σ : Fin (NF X) → ℕ) : mszOut (embF w hw) (extF w σ) = 0 :=
  Nat.eq_zero_of_le_zero (mszOut_le_of _ fun j hj => by rw [extF_off w hw σ hj, Nat.size_zero])

end Ext

/-! ### The formula part's head states -/

theorem append_lt {α : Type} {m k : ℕ} (u : Fin m → α) (y : Fin k → α) (i : Fin (m + k)) (h : i.val < m) :
    Fin.append u y i = u ⟨i.val, h⟩ := by
  have e : i = Fin.castAdd k ⟨i.val, h⟩ := Fin.ext rfl
  conv_lhs => rw [e]
  exact Fin.append_left _ _ _

theorem append_ge {α : Type} {m k : ℕ} (u : Fin m → α) (y : Fin k → α) (i : Fin (m + k)) (h : m ≤ i.val) :
    Fin.append u y i = y ⟨i.val - m, by omega⟩ := by
  have e : i = Fin.natAdd m ⟨i.val - m, by omega⟩ := Fin.ext (by simp; omega)
  conv_lhs => rw [e]
  rw [Fin.append_right]

theorem append_mk_lt {α : Type} {m k : ℕ} (u : Fin m → α) (y : Fin k → α) (v : ℕ) (h : v < m + k) (hv : v < m) :
    Fin.append u y ⟨v, h⟩ = u ⟨v, hv⟩ := append_lt u y ⟨v, h⟩ hv

theorem append_mk_ge {α : Type} {m k : ℕ} (u : Fin m → α) (y : Fin k → α) (v : ℕ) (h : v < m + k) (hv : m ≤ v) :
    Fin.append u y ⟨v, h⟩ = y ⟨v - m, by omega⟩ := append_ge u y ⟨v, h⟩ hv

/-- The classified head: the node's top registers and its type code. -/
def fH (Θ : FullParams) (n d c : ℕ) (v : RegNode n) : Fin 15 → ℕ :=
  Fin.append (topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0) ![tyCode (Θ.nodeType d v)]

/-- The head at a node. -/
def fNode (n d c : ℕ) (v : RegNode n) : Fin 15 → ℕ :=
  Fin.append (topR n d (encE v.E) (encA v.A) 0 1 1 c 0 0 0 0 0 0) ![0]

/-- The head after a rejected attempt. -/
def fExit (n d c : ℕ) : Fin 15 → ℕ := Fin.append (topR n d 0 0 0 0 1 c 0 0 0 0 0 0) ![0]

/-- The formula part's final head, by the step's outcome. -/
def fOutH {n : ℕ} (d c : ℕ) (v : RegNode n) (u : Fin n) (o : Option (Finset (Fin n))) : Fin 15 → ℕ :=
  o.elim (fExit n d c) fun S => fNode n d c (v.expose u S)

theorem ext_head {X : ℕ} (w : ℕ) (t : Fin 14 → ℕ) (x : ℕ) :
    extF (X := X) w (Fin.append (Fin.append t ![x] : Fin 15 → ℕ) 0) =
      Function.update (Fin.append t (0 : Fin (w + 1) → ℕ)) (Fin.natAdd 14 0) x := by
  funext j
  unfold extF
  by_cases hj : j.val < 14
  · rw [dif_pos (by unfold NF; omega), Function.update_of_ne (fun h => by rw [h] at hj; simp at hj),
      append_lt _ _ j hj, append_mk_lt _ _ _ _ (by omega : j.val < 15), append_mk_lt _ _ _ _ hj]
  · by_cases h14 : j.val = 14
    · have hj' : j = Fin.natAdd 14 0 := Fin.ext (by simp [h14])
      subst hj'
      rw [dif_pos (by unfold NF; simp only [Fin.coe_natAdd, Fin.val_zero]; omega), Function.update_self, append_mk_lt _ _ _ _ (by simp),
        append_mk_ge _ _ _ _ (by simp)]
      simp
    · rw [Function.update_of_ne (fun h => h14 (by rw [h]; simp)), append_ge _ _ j (by omega)]
      split_ifs with h
      · rw [append_mk_ge _ _ _ _ (by omega : 15 ≤ j.val)]; rfl
      · rfl

theorem ext_head0 {X : ℕ} (w : ℕ) (t : Fin 14 → ℕ) :
    extF (X := X) w (Fin.append (Fin.append t ![0] : Fin 15 → ℕ) 0) = Fin.append t (0 : Fin (w + 1) → ℕ) := by
  rw [ext_head]
  funext j
  by_cases h : j = Fin.natAdd 14 0
  · subst h; simp
  · rw [Function.update_of_ne h]

theorem clsSt_eqF {X : ℕ} (w : ℕ) (Θ : FullParams) {n : ℕ} (d c : ℕ) (v : RegNode n) :
    clsSt w Θ n d c v = extF (X := X) w (Fin.append (fH Θ n d c v) 0) := by
  unfold fH clsSt nodeSt topSt tyR
  rw [ext_head]

theorem nodeSt_eqF {X : ℕ} (w : ℕ) {n : ℕ} (d c : ℕ) (v : RegNode n) :
    nodeSt (w + 1) n d c v = extF (X := X) w (Fin.append (fNode n d c v) 0) := by
  unfold fNode nodeSt topSt
  rw [ext_head0]

theorem exitSt_eqF {X : ℕ} (w : ℕ) (n d c : ℕ) :
    exitSt (w + 1) n d c none = extF (X := X) w (Fin.append (fExit n d c) 0) := by
  unfold fExit exitSt topSt
  rw [ext_head0]

/-! ### Register sizes at formula nodes -/

theorem size_le_nn {x n : ℕ} (h : x ≤ n) : Nat.size x ≤ n * n + 3 :=
  (Nat.size_le_size h).trans ((Nat.size_le.2 Nat.lt_two_pow_self).trans (by nlinarith))

theorem size_le_nn' {x n : ℕ} (h : Nat.size x ≤ n * n + 1) : Nat.size x ≤ n * n + 3 := by omega

theorem msz_zero_fn (k : ℕ) : msz (0 : Fin k → ℕ) = 0 :=
  Nat.eq_zero_of_le_zero (RM.msz_le_of _ _ fun i => by simp)

theorem msz_fH (Θ : FullParams) {n : ℕ} (d c : ℕ) (v : RegNode n) (hd : d ≤ n) (hc : c ≤ 1) :
    msz (fH Θ n d c v) ≤ n * n + 3 := by
  have hE := size_encE_le v.E
  have hA := size_encA_le v.A
  have ht : Nat.size (tyCode (Θ.nodeType d v)) ≤ 3 :=
    Nat.size_le.2 (by cases Θ.nodeType d v <;> simp [tyCode] <;> norm_num)
  have hcs : Nat.size c ≤ n * n + 3 := (Nat.size_le_size hc).trans (by rw [Nat.size_one]; omega)
  unfold fH
  refine (msz_append_le _ _).trans (max_le (RM.msz_le_of _ _ fun i => ?_) (RM.msz_le_of _ _ fun i => ?_))
  · fin_cases i <;> simp
    all_goals first | exact size_le_nn le_rfl | exact size_le_nn hd | exact size_le_nn' hE | exact size_le_nn' hA | exact hcs | omega
  · fin_cases i; simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_fin_one]; omega

theorem msz_PinF {n : ℕ} (d : ℕ) (E A : ℕ) (u : Fin n) (hd : d ≤ n) (hE : Nat.size E ≤ n * n + 1)
    (hA : Nat.size A ≤ n * n + 1) : msz (Pin n d E A u) ≤ n * n + 3 := by
  unfold Pin
  refine (msz_append_le _ _).trans (max_le (RM.msz_le_of _ _ fun i => ?_) (RM.msz_le_of _ _ fun i => ?_))
  · fin_cases i <;> simp [cr]
  · unfold propB
    split_ifs
    all_goals first | exact size_le_nn le_rfl | exact size_le_nn hd | exact size_le_nn' hE | exact size_le_nn' hA | exact size_le_nn u.2.le | simp

theorem msz_sigF {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (hd : d ≤ n) {X : ℕ} :
    msz (Fin.append (Pin n d (encE v.E) (encA v.A) u) (0 : Fin (2 + X) → ℕ)) ≤ n * n + 3 :=
  (msz_append_le _ _).trans (max_le (msz_PinF d _ _ u hd (size_encE_le _) (size_encA_le _))
    (by rw [msz_zero_fn]; omega))

theorem msz_sbOutF {n : ℕ} (d : ℕ) (v : RegNode n) (u : Fin n) (hd : d ≤ n) {X : ℕ}
    (o : Option (Finset (Fin n))) :
    msz (sbOut (Fin.append (Pin n d (encE v.E) (encA v.A) u) (0 : Fin (2 + X) → ℕ)) (riF X) (encE (n := n)) o) ≤
      n * n + 3 := by
  have h1 := msz_sigF d v u hd (X := X)
  cases o with
  | none => exact (msz_append_le _ _).trans (max_le ((msz_hzero_le 0 (by omega)).trans (by omega)) h1)
  | some S =>
    refine (msz_append_le _ _).trans (max_le ((msz_hzero_le 1 le_rfl).trans (by omega)) ?_)
    exact (RM.msz_update_le _ _ _).trans (max_le h1 (size_le_nn' (size_encE_le S)))

theorem resDeg_pos_formula (hΘ : Θ.Supported) {n d : ℕ} {v : RegNode n}
    (hform : (Θ.nodeType d v).isFormula = true) {j : Fin n} (hj : j ∈ v.residual) : 0 < v.resDeg d j := by
  obtain ⟨h1, -, -⟩ := Θ.nonsevere_facts (Θ.severe_false_of_formula hform hj)
  have hε : 0 < Θ.ε := hΘ.1.ε_pos
  rcases Nat.eq_zero_or_pos (v.resDeg d j) with h0 | h0
  · unfold ratio at h1; rw [h0] at h1; simp at h1; linarith
  · exact h0

theorem KSbN_poly (k c₀ e₁ e : ℕ) (KC₁ KC : Polynomial ℕ) (cc₁ cc : ℕ) (PS : Polynomial ℕ) (CS n₁ n₂ : ℕ) :
    PolyBdN (fun n => KSbN (KPqN k c₀ e₁ n * 2 ^ 53) (KC₁.eval n) (KPqN k c₀ e n * 2 ^ 53)
      (KC.eval n) 53 cc₁ 53 cc k (n * n + 3) (n * n + 3) (n * n + 1) +
      detK k 0 (PS.eval n) (PS.eval n) CS n₁ + detK k 0 (PS.eval n) (PS.eval n) CS n₂) := by
  have hq1 := KPqN_poly k c₀ e₁
  have hq2 := KPqN_poly k c₀ e
  have hk1 : PolyBdN (fun n => KC₁.eval n) := PolyBdN.poly KC₁ PolyBdN.id
  have hk2 : PolyBdN (fun n => KC.eval n) := PolyBdN.poly KC PolyBdN.id
  have hps : PolyBdN (fun n => PS.eval n) := PolyBdN.poly PS PolyBdN.id
  unfold KSbN KHuberN KWalkN KWQN KWTN KAccN KPN KPS KP0 KR detK
  repeat (first
    | with_reducible exact PolyBdN.const _
    | with_reducible exact hq1 | with_reducible exact hq2 | with_reducible exact hk1 | with_reducible exact hk2
    | with_reducible exact hps
    | with_reducible exact PolyBdN.id
    | with_reducible apply PolyBdN.add
    | with_reducible apply PolyBdN.mul
    | with_reducible apply PolyBdN.pow
    | with_reducible apply PolyBdN.max
    | with_reducible apply PolyBdN.opc)

/-! ### The leaf from its parts -/

/-- **The formula leaf from its parts**: a setup program writing Huber's input (`B̃`, the slack, and the proposal's
input at the exposed vertex), an output program writing the child's node state (or the rejection), and a coin machine
for the base coins, from the base region and from the acceptance stage's, with polynomial constants. -/
theorem formula_leaf_of_parts (hΘ : Θ.Supported) (hex : Θ.ExactAll) {X : ℕ} (fSet fOut : LS (NF X))
    (cRS : RS (ABr X)) (PS : Polynomial ℕ) (hPS : ∀ n, n * n + 3 ≤ PS.eval n) (CS : ℕ) (hsc : fSet.mc ≤ CS)
    (hoc : fOut.mc ≤ CS)
    (hset : ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty → ∀ c ≤ 1, ∀ v : RegNode n,
      Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → (Θ.nodeType d v).isFormula = true →
      0 < Θ.U n d v → ∀ h : v.residual.Nonempty,
      LS.Run fSet (Fin.append (fH Θ n d c v) 0) (Fin.append (fH Θ n d c v)
        (hIn (Fin.append (Pin n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h)) 0)
          (Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h)).num.toNat
          (Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h)).den (slack v).num.toNat (slack v).den))
        (PS.eval n) (PS.eval n))
    (hout : ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty → ∀ c ≤ 1, ∀ v : RegNode n,
      Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → (Θ.nodeType d v).isFormula = true →
      0 < Θ.U n d v → ∀ h : v.residual.Nonempty, ∀ o : Option (Finset (Fin n)),
      LS.Run fOut (Fin.append (fH Θ n d c v) (sbOut (Fin.append (Pin n d (encE v.E) (encA v.A)
          (RegNode.exposed (Θ.rule d) v h)) 0) (riF X) (encE (n := n)) o))
        (Fin.append (fOutH d c v (RegNode.exposed (Θ.rule d) v h) o) 0) (PS.eval n) (PS.eval n))
    (Ec Ccc : ℕ)
    (hcoin : ∀ k e', Ec ≤ e' → ∃ (KC : Polynomial ℕ) (cc : ℕ), cc ≤ Ccc ∧ ∀ n d, 2 * d ≤ n - 1 →
      (regAdj n d).Nonempty → ∀ v : RegNode n,
      Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → (Θ.nodeType d v).isFormula = true →
      0 < Θ.U n d v → ∀ h : v.residual.Nonempty, ∀ b S,
      (proposal d v (RegNode.exposed (Θ.rule d) v h)).dist S ≠ 0 →
      Impl (cRS.den k b (Fin.append (Pout n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S) 0))
        (Θ.coinFor d v (RegNode.exposed (Θ.rule d) v h) S)
        (fun B => Fin.append (Pout n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S)
          (Function.update 0 (Fin.castAdd X 0) B.toNat))
        (((KC.eval n : ℕ) : ℝ≥0∞) * (((b + 1) ^ cc : ℕ) : ℝ≥0∞)) e' ∧
      Impl (cRS.den k b (Fin.append (Pout n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S)
          (Function.update 0 (Fin.castAdd X 1) 1)))
        (Θ.coinFor d v (RegNode.exposed (Θ.rule d) v h) S)
        (fun B => Fin.append (Pout n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S)
          (Function.update (Function.update 0 (Fin.castAdd X 1) 1) (Fin.castAdd X 0) B.toNat))
        (((KC.eval n : ℕ) : ℝ≥0∞) * (((b + 1) ^ cc : ℕ) : ℝ≥0∞)) e')
    (e : ℕ) (he : max Ec 224 + max 53 Ccc ≤ e) :
    ∃ w₀, ∀ w ≥ w₀, ∃ R : RS (14 + (w + 1)), ∀ k, ∃ K : Polynomial ℕ,
      PartSpec w Θ e R (fun t => t = .outOfBand ∨ t = .tame) k K := by
  classical
  set c₀ : ℕ := ⌈Θ.formC⌉₊ + 2 with hc₀
  set e₁ : ℕ := max Ec 224 with he₁
  refine ⟨NY X, fun w hw => ?_⟩
  have hw' : NF X ≤ 14 + (w + 1) := by unfold NF; omega
  refine ⟨(FR c₀ X cRS fSet fOut).rename (embF w hw'), fun k => ?_⟩
  obtain ⟨KC₁, cc₁, hcc₁, hC₁⟩ := hcoin k e₁ (le_max_left _ _)
  obtain ⟨KC, cc, hcc, hC⟩ := hcoin k e (by omega)
  obtain ⟨Cp, p, hpoly⟩ := KSbN_poly k c₀ e₁ e KC₁ KC cc₁ cc PS CS fOut.nnm fSet.nnm
  refine ⟨Polynomial.C Cp * (Polynomial.X + Polynomial.C 2) ^ p, ?_⟩
  intro n d h2 hne c hc v hvis hU hsel
  have hform : (Θ.nodeType d v).isFormula = true := by rcases hsel with h | h <;> rw [h] <;> rfl
  obtain ⟨hv, hm4, htame⟩ := Θ.formula_node_facts hΘ h2 hne hvis hform
  have hU' : 0 < Θ.Ureal d v := ENNReal.ofReal_pos.1 hU
  have hres : v.residual.Nonempty := residual_nonempty_of_formula Θ d v hform
  set u := RegNode.exposed (Θ.rule d) v hres with hu
  obtain ⟨hiff, hrest⟩ := formula_conds Θ d v hform (hex n d h2 hne v hvis)
  obtain ⟨hBt2, -, -, -⟩ := hrest hU' hres
  have hcover := (RegNode.completions_partition d (Θ.rule d) v hres).2
  have hch : RegNode.children d (Θ.rule d) v = (v.nbhds d u).image (v.expose u) := by
    unfold RegNode.children; rw [dif_pos hres]
  have hcard : 0 < (v.completions d).card := hiff.2 hU'
  have hnb : (v.nbhds d u).Nonempty := by
    obtain ⟨G, hG⟩ := Finset.card_pos.1 hcard
    rw [hcover, hch] at hG
    obtain ⟨c', hc', -⟩ := Finset.mem_biUnion.1 hG
    obtain ⟨S, hS, -⟩ := Finset.mem_image.1 hc'
    exact ⟨S, hS⟩
  have hk : v.resDeg d u ≤ (v.cands d u).card := Finset.powersetCard_nonempty.1 hnb
  have hcands : (v.cands d u).Nonempty := Finset.card_pos.1
    (lt_of_lt_of_le (Θ.resDeg_pos_formula hΘ hform (RegNode.exposed_mem _ v hres)) hk)
  have hn : 1 ≤ n := by obtain ⟨j, -⟩ := hres; exact j.pos
  have hd : d ≤ n := by omega
  have hC0 : Θ.formC + 2 ≤ (c₀ : ℝ) := by
    have := Nat.le_ceil Θ.formC
    rw [hc₀]; push_cast; linarith
  have hm4q : (4 : ℚ) ≤ v.m := by exact_mod_cast hm4
  have hε0 : 0 < slack v := by unfold slack; positivity
  have hε1 : slack v ≤ 161 / 250 := by
    unfold slack; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hfH := msz_fH Θ d c v hd hc
  have hfp := Θ.formPart_impl v u hn hd htame (by omega) hC0 (k := k) (e₁ := e₁) (e := e) (le_max_right _ _)
    hcands hk cRS fSet fOut (fH Θ n d c v) (fH Θ n d c v) (Fs := fun o => Fin.append (fOutH d c v u o) 0)
    (Θ.Btilde d v u) (slack v) (hset n d h2 hne c hc v hvis hform hU hres) hsc
    ((msz_append_le _ _).trans (max_le (hfH.trans (hPS n)) (by rw [msz_zero_fn]; omega)))
    (hout n d h2 hne c hc v hvis hform hU hres)
    (fun o => (msz_append_le _ _).trans (max_le (hfH.trans (hPS n)) ((msz_sbOutF d v u hd o).trans (hPS n))))
    hoc ((KC₁.eval n : ℕ) : ℝ≥0∞) cc₁
    (fun b S hS => (hC₁ n d h2 hne v hvis hform hU hres b S hS).1) ((KC.eval n : ℕ) : ℝ≥0∞) cc
    (fun b S hS => (hC n d h2 hne v hvis hform hU hres b S hS).2) hBt2 hε0 hε1 (by omega) (by omega)
  have hren := Impl.rename (embF_inj w hw') k 0 (FR c₀ X cRS fSet fOut) (extF w (Fin.append (fH Θ n d c v) 0))
    (by rw [mszOut_embF, extF_comp]; exact hfp)
  rw [clsSt_eqF (X := X)]
  refine (FullParams.Impl.attempt_form Θ hform hres (G := Sum.elim (nodeSt (w + 1) n d c) (exitSt (w + 1) n d c)) hren
    ?_ ?_).mono ?_
  · rw [merge_embF]; exact (exitSt_eqF w n d c).symm
  · intro S; rw [merge_embF]; exact (nodeSt_eqF w d c _).symm
  · -- the constant
    have hb : max 0 (mszOut (Fin.natAdd 15) (Fin.append (fH Θ n d c v) (hIn (Fin.append (Pin n d (encE v.E)
        (encA v.A) u) (0 : Fin (2 + X) → ℕ)) (Θ.Btilde d v u).num.toNat (Θ.Btilde d v u).den (slack v).num.toNat
        (slack v).den))) ≤ n * n + 3 := max_le (Nat.zero_le _) ((mszOut_natAdd_le _ _).trans hfH)
    refine le_trans (add_le_add (add_le_add (KSb_le _ _ _ _ _ _ _ _ _ _ _ _) le_rfl) le_rfl) ?_
    have hmono := KSbN_mono (cq := 53) (cc := cc₁) (cqA := 53) (ccA := cc) (k := k)
      (le_refl (KPqN k c₀ e₁ n * 2 ^ 53)) (le_refl (KC₁.eval n)) (le_refl (KPqN k c₀ e n * 2 ^ 53))
      (le_refl (KC.eval n)) hb (msz_sigF d v u hd (X := X)) (le_refl (n * n + 1))
    have hfin := hpoly n
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_C]
    calc ((KSbN (KPqN k c₀ e₁ n * 2 ^ 53) (KC₁.eval n) (KPqN k c₀ e n * 2 ^ 53) (KC.eval n) 53 cc₁ 53 cc k _ _
          (n * n + 1) : ℕ) : ℝ≥0∞) + (detK k 0 (PS.eval n) (PS.eval n) CS fOut.nnm : ℝ≥0∞) +
          (detK k 0 (PS.eval n) (PS.eval n) CS fSet.nnm : ℝ≥0∞)
        ≤ ((KSbN (KPqN k c₀ e₁ n * 2 ^ 53) (KC₁.eval n) (KPqN k c₀ e n * 2 ^ 53) (KC.eval n) 53 cc₁ 53 cc k
          (n * n + 3) (n * n + 3) (n * n + 1) + detK k 0 (PS.eval n) (PS.eval n) CS fOut.nnm +
          detK k 0 (PS.eval n) (PS.eval n) CS fSet.nnm : ℕ) : ℝ≥0∞) := by
          push_cast; gcongr; exact_mod_cast hmono
      _ ≤ _ := by exact_mod_cast hfin

/-! ### The parts' specifications -/

/-- **The setup's specification**: from the classified state, the formula part's setup writes Huber's input (`B̃` and
the slack as reduced fractions) and the proposal's input at the exposed vertex, in polynomially many steps on
polynomially many bits. -/
def SetupSpec (Θ : FullParams) (X : ℕ) (fSet : LS (NF X)) (PS : Polynomial ℕ) : Prop :=
  ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty → ∀ c ≤ 1, ∀ v : RegNode n,
    Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → (Θ.nodeType d v).isFormula = true →
    0 < Θ.U n d v → ∀ h : v.residual.Nonempty,
    LS.Run fSet (Fin.append (fH Θ n d c v) 0) (Fin.append (fH Θ n d c v)
      (hIn (Fin.append (Pin n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h)) 0)
        (Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h)).num.toNat
        (Θ.Btilde d v (RegNode.exposed (Θ.rule d) v h)).den (slack v).num.toNat (slack v).den))
      (PS.eval n) (PS.eval n)

/-- **The output's specification**: from the SAR-BF step's result, the formula part's output writes the child's
node state (or the rejection) and clears the rest, in polynomially many steps on polynomially many bits. -/
def OutSpec (Θ : FullParams) (X : ℕ) (fOut : LS (NF X)) (PS : Polynomial ℕ) : Prop :=
  ∀ n d, 2 * d ≤ n - 1 → (regAdj n d).Nonempty → ∀ c ≤ 1, ∀ v : RegNode n,
    Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → (Θ.nodeType d v).isFormula = true →
    0 < Θ.U n d v → ∀ h : v.residual.Nonempty, ∀ o : Option (Finset (Fin n)),
    LS.Run fOut (Fin.append (fH Θ n d c v) (sbOut (Fin.append (Pin n d (encE v.E) (encA v.A)
        (RegNode.exposed (Θ.rule d) v h)) 0) (riF X) (encE (n := n)) o))
      (Fin.append (fOutH d c v (RegNode.exposed (Θ.rule d) v h) o) 0) (PS.eval n) (PS.eval n)

/-- **The coin machine's specification**: for every size exponent `e' ≥ Ec`, the base coins of SAR-BF at every
proposal outcome, from the base region (`rf = 0`) and from the acceptance stage's (`rf = 1`), with a constant
polynomial in `n` times `(b + 1)^cc`, `cc ≤ Ccc`. -/
def CoinSpec (Θ : FullParams) (X : ℕ) (cRS : RS (ABr X)) (Ec Ccc : ℕ) : Prop :=
  ∀ k e', Ec ≤ e' → ∃ (KC : Polynomial ℕ) (cc : ℕ), cc ≤ Ccc ∧ ∀ n d, 2 * d ≤ n - 1 →
    (regAdj n d).Nonempty → ∀ v : RegNode n,
    Visitable (Θ.tree n d) (Θ.programs n d) (RegNode.root n) v → (Θ.nodeType d v).isFormula = true →
    0 < Θ.U n d v → ∀ h : v.residual.Nonempty, ∀ b S,
    (proposal d v (RegNode.exposed (Θ.rule d) v h)).dist S ≠ 0 →
    Impl (cRS.den k b (Fin.append (Pout n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S) 0))
      (Θ.coinFor d v (RegNode.exposed (Θ.rule d) v h) S)
      (fun B => Fin.append (Pout n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S)
        (Function.update 0 (Fin.castAdd X 0) B.toNat))
      (((KC.eval n : ℕ) : ℝ≥0∞) * (((b + 1) ^ cc : ℕ) : ℝ≥0∞)) e' ∧
    Impl (cRS.den k b (Fin.append (Pout n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S)
        (Function.update 0 (Fin.castAdd X 1) 1)))
      (Θ.coinFor d v (RegNode.exposed (Θ.rule d) v h) S)
      (fun B => Fin.append (Pout n d (encE v.E) (encA v.A) (RegNode.exposed (Θ.rule d) v h) S)
        (Function.update (Function.update 0 (Fin.castAdd X 1) 1) (Fin.castAdd X 0) B.toNat))
      (((KC.eval n : ℕ) : ℝ≥0∞) * (((b + 1) ^ cc : ℕ) : ℝ≥0∞)) e'

/-- The coin machine's size-exponent threshold. -/
def coinE : ℕ := 400

/-- The coin machine's bound on the bit-bound exponent. -/
def coinC : ℕ := 200

/-- The formula leaf's size-exponent threshold, for a coin machine's threshold `cE`. -/
def formE (cE : ℕ) : ℕ := max cE 224 + max 53 coinC

theorem PS_le (P Q : Polynomial ℕ) (n : ℕ) : P.eval n ≤ (P + Q + Polynomial.X ^ 2 + 3).eval n := by
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; omega

theorem PS_le' (P Q : Polynomial ℕ) (n : ℕ) : Q.eval n ≤ (P + Q + Polynomial.X ^ 2 + 3).eval n := by
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; omega

theorem PS_ge (P Q : Polynomial ℕ) (n : ℕ) : n * n + 3 ≤ (P + Q + Polynomial.X ^ 2 + 3).eval n := by
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]; nlinarith

/-- **The formula leaf from its specified parts.** -/
theorem formula_leaf_of_specs (hΘ : Θ.Supported) (hex : Θ.ExactAll) {X : ℕ} {fSet fOut : LS (NF X)}
    {cRS : RS (ABr X)} {P₁ P₂ : Polynomial ℕ} (hs : SetupSpec Θ X fSet P₁) (ho : OutSpec Θ X fOut P₂)
    {cE : ℕ} (hc : CoinSpec Θ X cRS cE coinC) (e : ℕ) (he : formE cE ≤ e) :
    ∃ w₀, ∀ w ≥ w₀, ∃ R : RS (14 + (w + 1)), ∀ k, ∃ K : Polynomial ℕ,
      PartSpec w Θ e R (fun t => t = .outOfBand ∨ t = .tame) k K :=
  Θ.formula_leaf_of_parts hΘ hex fSet fOut cRS (P₁ + P₂ + Polynomial.X ^ 2 + 3) (PS_ge P₁ P₂)
    (max fSet.mc fOut.mc) (le_max_left _ _) (le_max_right _ _)
    (fun n d h2 hne c hc' v hv hf hU h => (hs n d h2 hne c hc' v hv hf hU h).mono (PS_le _ _ n) (PS_le _ _ n))
    (fun n d h2 hne c hc' v hv hf hU h o =>
      (ho n d h2 hne c hc' v hv hf hU h o).mono (PS_le' _ _ n) (PS_le' _ _ n))
    cE coinC hc e he

end

end FullParams

end RegularSampling
