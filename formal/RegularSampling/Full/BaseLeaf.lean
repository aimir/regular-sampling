/-
  M5, Lemma BASE: the BASE leaf.

  The BASE part runs on a fixed register file of `NBB = 81` registers; on the node body's `14 + (w + 1)` registers
  (`w ≥ 66`) it is renamed by the inclusion, the extra registers staying zero (`extB`). At a BASE or BASE-fallback node
  the node body's attempt is `work(b, b)` followed by a uniform completion, where `b = 8^m (m+1)^4`
  (`attemptBody_base`). The machine's cost, about `2^{112 m}` times a polynomial in `n`, is absorbed into the declared
  work `b (b+1)^e ≥ 2^{3 m (e+1)}` (`Impl.work_absorb`, `KBN_bound`).
-/
import RegularSampling.Full.BaseRS
import RegularSampling.Full.NodeCost

namespace RegularSampling

namespace FullParams

open scoped ENNReal
open RM RM.Comp RegularSampling.Rand BaseCount BaseNode

noncomputable section

/-! ### Zero extension -/

section Ext

variable (w : ℕ) (hw : 66 ≤ w)

theorem NBB_eq : NBB = 81 := rfl

theorem NBB_le (hw : 66 ≤ w) : NBB ≤ 14 + (w + 1) := by rw [NBB_eq]; omega

/-- The inclusion of the BASE part's registers. -/
def embB : Fin NBB → Fin (14 + (w + 1)) := Fin.castLE (NBB_le w hw)

theorem embB_inj : Function.Injective (embB w hw) := Fin.castLE_injective _

/-- Extension by zero registers. -/
def extB (σ : Fin NBB → ℕ) : Fin (14 + (w + 1)) → ℕ := fun j => if h : j.val < NBB then σ ⟨j.val, h⟩ else 0

theorem extB_emb (σ : Fin NBB → ℕ) (i : Fin NBB) : extB w σ (embB w hw i) = σ i := by
  unfold extB embB; simp [i.2]

theorem extB_comp (σ : Fin NBB → ℕ) : extB w σ ∘ embB w hw = σ := funext (extB_emb w hw σ)

theorem extB_off (σ : Fin NBB → ℕ) {j : Fin (14 + (w + 1))} (hj : ∀ i, embB w hw i ≠ j) : extB w σ j = 0 := by
  unfold extB
  rw [dif_neg]
  intro h
  exact hj ⟨j.val, h⟩ (Fin.ext rfl)

theorem merge_embB (σ σ' : Fin NBB → ℕ) : merge (embB w hw) (extB w σ) σ' = extB w σ' :=
  merge_eq_of (embB_inj w hw) _ _ _ (fun i => extB_emb w hw σ' i)
    (fun j hj => by rw [extB_off w hw σ' hj, extB_off w hw σ hj])

theorem mszOut_embB (σ : Fin NBB → ℕ) : mszOut (embB w hw) (extB w σ) = 0 :=
  Nat.eq_zero_of_le_zero (mszOut_le_of _ fun j hj => by rw [extB_off w hw σ hj, Nat.size_zero])

/-- Extension of the lower registers. -/
def extYB (y : Fin (GN + (12 + KN)) → ℕ) : Fin (w + 1) → ℕ := fun j => if h : j.val < GN + (12 + KN) then y ⟨j.val, h⟩ else 0

theorem extB_append (t : Fin 14 → ℕ) (y : Fin (GN + (12 + KN)) → ℕ) :
    extB w (Fin.append t y) = Fin.append t (extYB w y) := by
  have hN : NBB = 81 := rfl
  have hG : GN + (12 + KN) = 67 := rfl
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [Fin.append_left]
    unfold extB
    rw [dif_pos (by simp; omega)]
    have : (⟨(Fin.castAdd (w + 1) i).val, by simp; omega⟩ : Fin NBB) = Fin.castAdd _ i := Fin.ext rfl
    rw [this, Fin.append_left]
  · rw [Fin.append_right]
    unfold extB extYB
    by_cases h : i.val < GN + (12 + KN)
    · rw [dif_pos (by simp; omega), dif_pos h]
      have : (⟨(Fin.natAdd 14 i).val, by simp; omega⟩ : Fin NBB) = Fin.natAdd 14 ⟨i.val, h⟩ := Fin.ext rfl
      rw [this, Fin.append_right]
    · rw [dif_neg (by simp; omega), dif_neg h]

theorem extYB_zero : extYB w (0 : Fin (GN + (12 + KN)) → ℕ) = (0 : Fin (w + 1) → ℕ) := by
  funext j; unfold extYB; split_ifs <;> rfl

theorem extYB_single (c : ℕ) :
    extYB w (Function.update (0 : Fin (GN + (12 + KN)) → ℕ) 0 c) = Function.update (0 : Fin (w + 1) → ℕ) 0 c := by
  funext j
  unfold extYB
  by_cases h0 : j = 0
  · subst h0; simp
  · rw [Function.update_of_ne h0]
    split_ifs with h
    · rw [Function.update_of_ne]
      · rfl
      · intro e; apply h0; ext; simp only [Fin.ext_iff] at e; simpa using e
    · rfl

end Ext

/-! ### The states -/

theorem bst_zero (t : Fin 14 → ℕ) :
    bstate t (gS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0)
      (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) = Fin.append t 0 := by
  unfold bstate
  congr 1
  funext i
  fin_cases i <;> rfl

theorem bst_ty (t : Fin 14 → ℕ) (ty : ℕ) :
    bstate t (gS ty 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (aX 0 0 0 0 0 0 0 0 0 0 0 0)
      (kS 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) =
      Fin.append t (Function.update (0 : Fin (GN + (12 + KN)) → ℕ) 0 ty) := by
  unfold bstate
  congr 1
  funext i
  fin_cases i <;> rfl

section States

variable (w : ℕ) (hw : 66 ≤ w) {n : ℕ} (d c : ℕ)

theorem clsSt_eqB (Θ : FullParams) (v : RegNode n) :
    clsSt w Θ n d c v = extB w (entB d c (tyCode (Θ.nodeType d v)) v) := by
  unfold clsSt entB nodeSt topSt
  rw [bst_ty, extB_append, extYB_single]
  show Function.update (Fin.append _ 0) (Fin.natAdd 14 0) _ = _
  rw [ap_uR]

theorem exitB_eq (x : RegNode n ⊕ Option (Fin n → Fin n → Bool)) :
    extB w (exitB n d c x) = Sum.elim (nodeSt (w + 1) n d c) (exitSt (w + 1) n d c) x := by
  unfold exitB
  rw [bst_zero, extB_append, extYB_zero]
  rcases x with v' | _ | H <;> rfl

end States

/-! ### The attempt at a BASE node -/

variable (Θ : FullParams)

theorem attemptBody_base {n d : ℕ} {v : RegNode n} (h : Θ.nodeType d v = .base ∨ Θ.nodeType d v = .baseFallback) :
    attemptBody (Θ.programs n d) v =
      Rand.bind (Rand.bind (Rand.work (baseWork v) (baseWork v)) fun _ => Rand.map some (Rand.uniform (v.completions d)))
        fun o => Rand.pure (Sum.inr o) := by
  have ht : (Θ.programs n d).isTerminal v = true := by
    rcases h with h | h <;> simp [programs, h, NodeType.isFormula]
  unfold attemptBody
  rw [if_pos ht]
  show Rand.bind (Θ.termProg d v) _ = _
  have : Θ.termProg d v = Rand.bind (Rand.work (baseWork v) (baseWork v)) fun _ =>
      Rand.map some (Rand.uniform (v.completions d)) := by
    unfold termProg; rcases h with h | h <;> rw [h]
  rw [this]

/-- **Declared work absorbs a cost overhead.** -/
theorem Impl.work_absorb {α β : Type} {e : ℕ} {p : Rand α} {q : Rand β} {F : β → α} {K : ℝ≥0∞}
    (h : Impl p q F K e) {Q : ℝ≥0∞} (hq : q.cost e ≤ Q) (c s : ℕ) {K' : ℝ≥0∞}
    (hK : K * (Q + 1) ≤ K' * ((c * (s + 1) ^ e : ℕ) + 1)) :
    Impl p (Rand.bind (Rand.work c s) fun _ => q) F K' e := by
  refine ⟨fun G => by rw [h.1 G, tsum_work], ?_⟩
  refine h.2.trans ?_
  rw [Rand.cost_bind_work]
  calc K * (q.cost e + 1) ≤ K * (Q + 1) := by gcongr
    _ ≤ K' * ((c * (s + 1) ^ e : ℕ) + 1) := hK
    _ ≤ K' * ((c * (s + 1) ^ e : ℕ) + q.cost e + 1) := by gcongr; exact le_self_add

/-! ### The cost bound -/

/-- The BASE part's cost bound, in `ℕ`. -/
def KBN (k n m : ℕ) : ℕ :=
  24 * KR k (Nat.size (VB n m)) * 5 + detK k 0 (SUn m n + 1000) (Nat.size (VB n m)) 3 19 +
    detK k 0 (SPre n m) (Nat.size (VB n m)) 3 19

theorem bPre_nnm : bPre.nnm = 19 := by decide
theorem bPost_nnm : bPost.nnm = 19 := by decide

theorem KB_eq (k n m : ℕ) : KB k n m = (KBN k n m : ℝ≥0∞) := by
  unfold KB KBN
  rw [bPre_nnm, bPost_nnm]
  have h5 : (4 + 1 : ℝ≥0∞) = ((5 : ℕ) : ℝ≥0∞) := by norm_num
  have h24 : (24 : ℝ≥0∞) = ((24 : ℕ) : ℝ≥0∞) := by norm_num
  rw [h5, h24, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add]

theorem upow {u : ℕ} (hu : 1 ≤ u) {i j : ℕ} (h : i ≤ j) : u ^ i ≤ u ^ j := Nat.pow_le_pow_right hu h

theorem SPre_le {n m u : ℕ} (hu : 1 ≤ u) (hm : m ≤ u) (hn : n ≤ u) (ht : 2 ^ m ≤ u) (h4 : 4 ^ m ≤ u * u) :
    SPre n m ≤ 100000 * u ^ 6 := by
  have h1 : SPre n m ≤ u * (72 * u + 1000 + 6) + 2000 + ((12 * (u * u + 1) + 12 * u + (u + 1) * ((u * u) *
      ((2 * u * (600 + 6) + u * ((606 * u + u * (126 * u + 400 + 6) + 12 * (u * u) + 1500) + 6) + 2000) + 6) + 400 + 6) +
      1000) + (u * (126 * u + 400 + 6) + 12 * (u * u) + 1000)) := by
    unfold SPre SDP SRound FullParams.SCode SMask
    gcongr
  refine h1.trans ?_
  have := upow hu (show 0 ≤ 6 by norm_num); have := upow hu (show 1 ≤ 6 by norm_num)
  have := upow hu (show 2 ≤ 6 by norm_num); have := upow hu (show 3 ≤ 6 by norm_num)
  have := upow hu (show 4 ≤ 6 by norm_num); have := upow hu (show 5 ≤ 6 by norm_num)
  ring_nf
  ring_nf at *
  omega

theorem SPost_le {n m u : ℕ} (hu : 1 ≤ u) (hm : m ≤ u) (hn : n ≤ u) (ht : 2 ^ m ≤ u) (h4 : 4 ^ m ≤ u * u) :
    SUn m n + 1000 ≤ 100000 * u ^ 6 := by
  have h1 : SUn m n + 1000 ≤ u * ((12 * u + u * ((606 * u + u * (126 * u + 400 + 6) + 12 * (u * u) + 3000) + 6) +
      606 * u + u * ((2 * (12 * (u * u) + 10) + 1500) + 6) + 3000) + 6) + 1000 + 1000 := by
    unfold SUn SUStep SUMask SEdge
    gcongr
  refine h1.trans ?_
  have := upow hu (show 0 ≤ 6 by norm_num); have := upow hu (show 1 ≤ 6 by norm_num)
  have := upow hu (show 2 ≤ 6 by norm_num); have := upow hu (show 3 ≤ 6 by norm_num)
  have := upow hu (show 4 ≤ 6 by norm_num); have := upow hu (show 5 ≤ 6 by norm_num)
  ring_nf
  ring_nf at *
  omega

theorem detK_leB {k S W : ℕ} {u : ℕ} (hu : 1 ≤ u) (hW : W ≤ u * u + 1) (hS : S ≤ 100000 * u ^ 6) :
    detK k 0 S W 3 19 ≤ 100000 * opc k 0 * 118 ^ 53 * u ^ 112 := by
  unfold detK
  have h1 := opc_scale k (max 0 (max 1 (19 * (W + 3 + 1) + W)))
  have h2 : max 0 (max 1 (19 * (W + 3 + 1) + W)) + 1 ≤ 118 * u ^ 2 := by
    have : 1 ≤ u * u := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [sq]; omega
  calc S * opc k (max 0 (max 1 (19 * (W + 3 + 1) + W)))
      ≤ (100000 * u ^ 6) * (opc k 0 * (118 * u ^ 2) ^ 53) :=
        Nat.mul_le_mul hS (h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)))
    _ = 100000 * opc k 0 * 118 ^ 53 * u ^ 112 := by ring

theorem KR_scale (k W : ℕ) : KR k W = KR k 0 * (W + 1) ^ 53 := by unfold KR; ring

theorem KR_le' {k W u : ℕ} (hu : 1 ≤ u) (hW : W ≤ u * u + 1) : KR k W ≤ KR k 0 * 3 ^ 53 * u ^ 112 := by
  rw [KR_scale]
  have h2 : W + 1 ≤ 3 * u ^ 2 := by
    have : 1 ≤ u * u := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [sq]; omega
  calc KR k 0 * (W + 1) ^ 53 ≤ KR k 0 * (3 * u ^ 2) ^ 53 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
    _ = KR k 0 * 3 ^ 53 * u ^ 106 := by ring
    _ ≤ KR k 0 * 3 ^ 53 * u ^ 112 := Nat.mul_le_mul_left _ (upow hu (by norm_num))

/-- The constant of the BASE cost bound. -/
def CB (k : ℕ) : ℕ := 5 * (120 * (KR k 0 * 3 ^ 53) + 2 * (100000 * opc k 0 * 118 ^ 53))

/-- **The BASE part's cost is absorbed by the declared work**, up to a polynomial factor. -/
theorem KBN_bound (k e : ℕ) (he : 60 ≤ e) {n m : ℕ} (hm : m ≤ n) :
    KBN k n m * (4 * (n * n + 2) ^ (e + 1) + 1) ≤
      CB k * (n + 8) ^ (226 + 2 * e) * (8 ^ m * (m + 1) ^ 4 * (8 ^ m * (m + 1) ^ 4 + 1) ^ e + 1) := by
  set t := 2 ^ m with ht
  set u := (n + 8) ^ 2 * t with hu
  have ht1 : 1 ≤ t := Nat.one_le_two_pow
  have ha : 1 ≤ (n + 8) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.2 (by positivity)
  have htu : t ≤ u := Nat.le_mul_of_pos_left _ (by positivity)
  have hmt : m ≤ t := (Nat.lt_two_pow_self).le
  have hnu : n ≤ u := by
    have : n ≤ (n + 8) ^ 2 := by nlinarith
    exact this.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have h4 : 4 ^ m = t * t := by rw [ht, ← mul_pow]; norm_num
  have h4u : 4 ^ m ≤ u * u := by rw [h4]; exact Nat.mul_le_mul htu htu
  have hW : Nat.size (VB n m) ≤ u * u + 1 := by
    unfold VB; rw [Nat.size_pow, h4, hu]; ring_nf; exact le_rfl
  have hK : KBN k n m ≤ (CB k / 5) * u ^ 112 := by
    have e1 := KR_le' (k := k) hu1 hW
    have e2 := detK_leB (k := k) hu1 hW (SPost_le hu1 (hmt.trans htu) hnu htu h4u)
    have e3 := detK_leB (k := k) hu1 hW (SPre_le hu1 (hmt.trans htu) hnu htu h4u)
    unfold KBN CB
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    nlinarith
  have hQ : 4 * (n * n + 2) ^ (e + 1) + 1 ≤ 5 * (n + 8) ^ (2 * e + 2) := by
    have h1 : n * n + 2 ≤ (n + 8) ^ 2 := by nlinarith
    have h2 : (n * n + 2) ^ (e + 1) ≤ (n + 8) ^ (2 * e + 2) := by
      rw [show 2 * e + 2 = 2 * (e + 1) by ring, pow_mul]; exact Nat.pow_le_pow_left h1 _
    have h3 : 1 ≤ (n * n + 2) ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hbw : t ^ 112 ≤ 8 ^ m * (m + 1) ^ 4 * (8 ^ m * (m + 1) ^ 4 + 1) ^ e := by
    have h8 : 8 ^ m = t ^ 3 := by rw [ht, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hb : t ^ 3 ≤ 8 ^ m * (m + 1) ^ 4 := by rw [h8]; exact Nat.le_mul_of_pos_right _ (by positivity)
    calc t ^ 112 ≤ t ^ (3 + 3 * e) := upow ht1 (by omega)
      _ = t ^ 3 * (t ^ 3) ^ e := by rw [pow_add, pow_mul]
      _ ≤ 8 ^ m * (m + 1) ^ 4 * (8 ^ m * (m + 1) ^ 4 + 1) ^ e :=
          Nat.mul_le_mul hb (Nat.pow_le_pow_left (hb.trans (Nat.le_succ _)) _)
  have hu112 : u ^ 112 = (n + 8) ^ 224 * t ^ 112 := by rw [hu, mul_pow, ← pow_mul]
  have hCB : CB k = 5 * (CB k / 5) := by unfold CB; rw [Nat.mul_div_cancel_left _ (by norm_num)]
  calc KBN k n m * (4 * (n * n + 2) ^ (e + 1) + 1) ≤ ((CB k / 5) * u ^ 112) * (5 * (n + 8) ^ (2 * e + 2)) :=
        Nat.mul_le_mul hK hQ
    _ = CB k * (n + 8) ^ (226 + 2 * e) * t ^ 112 := by
        rw [hu112, hCB, show 226 + 2 * e = 224 + (2 * e + 2) by ring, pow_add]
        rw [Nat.mul_div_cancel_left _ (by norm_num)]
        ring
    _ ≤ CB k * (n + 8) ^ (226 + 2 * e) * (8 ^ m * (m + 1) ^ 4 * (8 ^ m * (m + 1) ^ 4 + 1) ^ e + 1) :=
        Nat.mul_le_mul_left _ (hbw.trans (Nat.le_succ _))

/-! ### The leaf -/

/-- **The BASE leaf.** -/
theorem base_leaf_proof (e : ℕ) (he : 60 ≤ e) :
    ∃ w₀, ∀ w ≥ w₀, ∃ R : RS (14 + (w + 1)), ∀ k, ∃ K : Polynomial ℕ,
      PartSpec w Θ e R (fun t => t = .base ∨ t = .baseFallback) k K := by
  refine ⟨66, fun w hw => ⟨basePart.rename (embB w hw), fun k => ?_⟩⟩
  refine ⟨Polynomial.C (CB k) * (Polynomial.X + Polynomial.C 8) ^ (226 + 2 * e), ?_⟩
  intro n d hd _ c hc v hvis hU hsel
  have hdn : d ≤ n := by omega
  have hne : (v.completions d).Nonempty := by
    have hU' : 0 < Θ.Ureal d v := by
      unfold FullParams.U at hU; exact ENNReal.ofReal_pos.1 hU
    unfold Ureal at hU'
    have hU2 : (0 : ℝ) < ((v.completions d).card : ℝ) := by
      rcases hsel with h | h <;> rw [h] at hU' <;> exact hU'
    exact Finset.card_pos.1 (by exact_mod_cast hU2)
  have h0 := impl_baseNBB Θ d c v hvis hne hdn hc (tyCode_le (Θ.nodeType d v)) k (e := e) (by omega)
  have h1 := Impl.reassoc_r (q := Rand.uniform (v.completions d)) (f := fun G => Rand.pure (some G))
    (g := fun o => Rand.pure (Sum.inr o : RegNode n ⊕ Option (Fin n → Fin n → Bool))) h0
  have hq : (Rand.bind (Rand.bind (Rand.uniform (v.completions d)) fun G => Rand.pure (some G)) fun o =>
      Rand.pure (Sum.inr o : RegNode n ⊕ Option (Fin n → Fin n → Bool))).cost e ≤
      ((4 * (n * n + 2) ^ (e + 1) : ℕ) : ℝ≥0∞) := by
    rw [cost_bind]
    simp only [cost_pure, mul_zero, tsum_zero, add_zero]
    rw [cost_bind]
    simp only [cost_pure, mul_zero, tsum_zero, add_zero]
    exact DegSeq.uniform_cost_le' e _ hne (by
      refine (Finset.card_le_univ _).trans (le_of_eq ?_)
      simp [← pow_mul])
  have h2 := Impl.work_absorb h1 hq (baseWork v) (baseWork v)
    (K' := (((Polynomial.C (CB k) * (Polynomial.X + Polynomial.C 8) ^ (226 + 2 * e)).eval n : ℕ) : ℝ≥0∞)) (by
      rw [KB_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
      unfold baseWork
      exact_mod_cast KBN_bound k e he (m_le v))
  have h3 := Impl.reassoc_r h2
  have h4 := Impl.rename (embB_inj w hw) k 0 basePart (extB w (entB d c (tyCode (Θ.nodeType d v)) v))
    (by rw [mszOut_embB, max_self, extB_comp]; exact h3)
  rw [clsSt_eqB, attemptBody_base Θ hsel]
  exact Impl.congr_F h4 fun x => by rw [merge_embB, exitB_eq]

end

end FullParams

end RegularSampling
