/-
  M5, layer F3: deterministic code. A ranked deterministic iteration is a point mass, with the sum of its step costs.
  `DetCode C F κ`: on every column list `cs`, the law of `C` is the point mass at `F cs` and its cost is at most
  `κ cs`. Deterministic code is closed under sequencing and ranked loops, gives operations at any abstraction level,
  and includes `normalize`, which removes zero top columns.
-/
import RegularSampling.Machine.RM.Abs
import RegularSampling.Machine.RM.Ops

namespace RegularSampling

namespace RM

open scoped ENNReal
open RegularSampling.Rand

section Iter

variable {σ α : Type} (f : σ → Rand (σ ⊕ α)) (step : σ → σ ⊕ α)

/-- **Ranked deterministic iterations are point masses.** -/
theorem iter_isPt (hf : ∀ s, IsPt (f s) (step s)) (rank : σ → ℕ) (hrank : ∀ s s', step s = .inl s' → rank s' < rank s)
    (fin : σ → α) (hfin : ∀ s, fin s = Sum.elim fin id (step s)) : ∀ s, IsPt (Rand.iter s f) (fin s) := by
  intro s G
  have hD : ∀ s s', (fun s x => (f s).dist x) s (.inl s') ≠ 0 → rank s' < rank s := by
    intro s s' h
    exact hrank s s' ((hf s).dist_ne h).symm
  have hV : ∀ s b, dl b (fin s) = stepOp (fun s x => (f s).dist x) (fun s b => dl b (fin s)) s b := by
    intro s b
    rw [stepOp_eq, hf s, hfin s]
    rcases step s with s' | a
    · rfl
    · rfl
  have : ∀ y, (Rand.iter s f).dist y = dl y (fin s) := fun y => by
    rw [dist_iter]; exact iterLim_eq_of_ranked _ rank hD _ hV s y
  simp_rw [this]
  exact tsum_dl (fin s) G

/-- **Ranked deterministic iterations: costs.** -/
theorem iter_cost (e : ℕ) (hf : ∀ s, IsPt (f s) (step s)) (rank : σ → ℕ)
    (hrank : ∀ s s', step s = .inl s' → rank s' < rank s) (Φ : σ → ℝ≥0∞)
    (hΦ : ∀ s, Φ s = (f s).cost e + Sum.elim Φ (fun _ => 0) (step s)) : ∀ s, (Rand.iter s f).cost e = Φ s := by
  intro s
  rw [cost_iter]
  have hD : ∀ s s', (fun s x => (f s).dist x) s (.inl s') ≠ 0 → rank s' < rank s := by
    intro s s' h
    exact hrank s s' ((hf s).dist_ne h).symm
  refine iterCostLim_eq_of_ranked _ _ rank hD Φ (fun s => ?_) s
  rw [costOp, hΦ s, hf s]

end Iter

variable {r : ℕ}

/-- Deterministic code: the law of `C` on `cs` is the point mass at `F cs`, with cost at most `κ cs`. -/
def DetCode (C : Code r) (F : List (Col r) → List (Col r)) (κ : List (Col r) → ℝ≥0∞) : Prop :=
  ∀ cs, IsPt (C.den cs) (F cs) ∧ (C.den cs).cost 1 ≤ κ cs

theorem DetCode.op (o : ColOp r) : DetCode (.op o) o.apply fun cs => (cs.length + 1 : ℝ≥0∞) := by
  intro cs
  refine ⟨fun G => by rw [Code.tsum_den_op], le_of_eq (Code.cost_den_op o cs)⟩

theorem DetCode.seq {C₁ C₂ : Code r} {F₁ F₂ : List (Col r) → List (Col r)} {κ₁ κ₂ : List (Col r) → ℝ≥0∞}
    (h₁ : DetCode C₁ F₁ κ₁) (h₂ : DetCode C₂ F₂ κ₂) :
    DetCode (.seq C₁ C₂) (fun cs => F₂ (F₁ cs)) fun cs => κ₁ cs + κ₂ (F₁ cs) := by
  intro cs
  obtain ⟨hp₁, hc₁⟩ := h₁ cs
  obtain ⟨hp₂, hc₂⟩ := h₂ (F₁ cs)
  refine ⟨fun G => ?_, ?_⟩
  · rw [Code.tsum_den_seq, hp₁ (fun x => ∑' y, (C₂.den x).dist y * G y), hp₂]
  · rw [Code.cost_den_seq, hp₁ (fun x => (C₂.den x).cost 1)]
    exact add_le_add hc₁ hc₂

theorem DetCode.mono {C : Code r} {F : List (Col r) → List (Col r)} {κ κ' : List (Col r) → ℝ≥0∞}
    (h : DetCode C F κ) (hκ : ∀ cs, κ cs ≤ κ' cs) : DetCode C F κ' :=
  fun cs => ⟨(h cs).1, (h cs).2.trans (hκ cs)⟩

theorem DetCode.ite {t : ColOp r} {acc : OpSt r → Bool} {C₁ C₂ : Code r} {F₁ F₂ : List (Col r) → List (Col r)}
    {κ₁ κ₂ : List (Col r) → ℝ≥0∞} (h₁ : DetCode C₁ F₁ κ₁) (h₂ : DetCode C₂ F₂ κ₂) :
    DetCode (.ite t acc C₁ C₂) (fun cs => if acc (t.final cs) then F₁ (t.apply cs) else F₂ (t.apply cs))
      fun cs => (cs.length + 1 : ℝ≥0∞) + if acc (t.final cs) then κ₁ (t.apply cs) else κ₂ (t.apply cs) := by
  intro cs
  refine ⟨fun G => ?_, ?_⟩
  · rw [Code.tsum_den_ite]
    dsimp only
    split_ifs
    · exact (h₁ _).1 G
    · exact (h₂ _).1 G
  · rw [Code.cost_den_ite]
    dsimp only
    refine add_le_add le_rfl ?_
    split_ifs
    · exact (h₁ _).2
    · exact (h₂ _).2

/-- **Ranked deterministic loops.** -/
theorem DetCode.loop {pre : Code r} {t : ColOp r} {acc : OpSt r → Bool} {c : Code r}
    {Fp Fc : List (Col r) → List (Col r)} {κp κc : List (Col r) → ℝ≥0∞}
    (hp : DetCode pre Fp κp) (hc : DetCode c Fc κc) (rank : List (Col r) → ℕ)
    (hrank : ∀ cs, acc (t.final (Fp cs)) = true → rank (Fc (t.apply (Fp cs))) < rank cs)
    (fin : List (Col r) → List (Col r))
    (hfin : ∀ cs, fin cs = if acc (t.final (Fp cs)) then fin (Fc (t.apply (Fp cs))) else t.apply (Fp cs))
    (Φ : List (Col r) → ℝ≥0∞)
    (hΦ : ∀ cs, κp cs + ((Fp cs).length + 1 : ℝ≥0∞) +
      (if acc (t.final (Fp cs)) then κc (t.apply (Fp cs)) + Φ (Fc (t.apply (Fp cs))) else 0) ≤ Φ cs) :
    DetCode (.loop pre t acc c) fin Φ := by
  set step : List (Col r) → List (Col r) ⊕ List (Col r) := fun cs =>
    if acc (t.final (Fp cs)) then .inl (Fc (t.apply (Fp cs))) else .inr (t.apply (Fp cs)) with hstep
  have hpt : ∀ cs, IsPt (Code.loopBody pre t acc c cs) (step cs) := by
    intro cs G
    rw [Code.loopBody, tsum_bind, (hp cs).1 (fun x' => ∑' z, (Rand.bind (Rand.work 1 x'.length) fun _ =>
      if acc (t.final x') then Rand.map Sum.inl (c.den (t.apply x')) else Rand.pure (Sum.inr (t.apply x'))).dist z
        * G z), tsum_work, hstep]
    simp only
    split_ifs
    · rw [tsum_rmap]; exact (hc _).1 fun y => G (.inl y)
    · rw [tsum_rpure]
  have hrank' : ∀ s s', step s = .inl s' → rank s' < rank s := by
    intro s s' h
    simp only [hstep] at h
    split_ifs at h with ha
    · simp only [Sum.inl.injEq] at h; rw [← h]; exact hrank s ha
  have hfin' : ∀ s, fin s = Sum.elim fin id (step s) := by
    intro s; rw [hfin s, hstep]; simp only; split_ifs <;> rfl
  intro cs
  refine ⟨iter_isPt _ step hpt rank hrank' fin hfin' cs, ?_⟩
  -- costs: by Park induction with the potential Φ
  rw [Code.den_loop, cost_iter]
  refine iterCost_le_of_super _ _ Φ (fun s => ?_) cs
  rw [costOp, (hpt s) (Sum.elim Φ fun _ => 0)]
  refine le_trans ?_ (hΦ s)
  rw [Code.loopBody, cost_bind, (hp s).1 (fun x' => (Rand.bind (Rand.work 1 x'.length) fun _ =>
      if acc (t.final x') then Rand.map Sum.inl (c.den (t.apply x')) else Rand.pure (Sum.inr (t.apply x'))).cost 1),
    cost_bind_work]
  simp only [hstep]
  split_ifs
  · rw [cost_map]
    simp only [Sum.elim_inl]
    calc (pre.den s).cost 1 + ((Fp s).length + 1 + (c.den (t.apply (Fp s))).cost 1) + Φ (Fc (t.apply (Fp s)))
        ≤ κp s + ((Fp s).length + 1 + κc (t.apply (Fp s))) + Φ (Fc (t.apply (Fp s))) := by
          gcongr
          · exact (hp s).2
          · exact (hc _).2
      _ = _ := by ring
  · rw [cost_pure]
    simp only [Sum.elim_inr, add_zero]
    gcongr
    exact (hp s).2

/-- Deterministic code gives an operation at any abstraction level that it commutes with. -/
def DetCode.toOpImpl {σ : Type} {abs : List (Col r) → σ} {Inv : List (Col r) → Prop} {C : Code r}
    {F : List (Col r) → List (Col r)} {κ : List (Col r) → ℝ≥0∞} (h : DetCode C F κ) (f : σ → σ) (κ' : σ → ℕ)
    (hF : ∀ cs, Inv cs → Inv (F cs) ∧ abs (F cs) = f (abs cs)) (hκ : ∀ cs, Inv cs → κ cs ≤ κ' (abs cs)) :
    OpImpl abs Inv f κ' :=
  ⟨C, fun cs hcs => ⟨fun G => by rw [(h cs).1 (fun y => G (abs y)), (hF cs hcs).2],
    fun y hy => by rw [(h cs).1.dist_ne hy]; exact (hF cs hcs).1, (h cs).2.trans (hκ cs hcs)⟩⟩

/-! ### Normal form -/

/-- Normal form: no zero top column. -/
def NF (cs : List (Col r)) : Prop := ∀ h : cs ≠ [], cs.getLast h ≠ zcol

/-- Remove zero top columns. -/
def trimAll (cs : List (Col r)) : List (Col r) := (cs.reverse.dropWhile fun c => decide (c = zcol)).reverse

theorem trimAll_eq (cs : List (Col r)) :
    trimAll cs = if ∃ h : cs ≠ [], cs.getLast h = zcol then trimAll cs.dropLast else cs := by
  rcases List.eq_nil_or_concat cs with h | ⟨l, c, h⟩
  · subst h; simp [trimAll]
  · subst h
    rw [List.concat_eq_append]
    simp only [trimAll, List.reverse_append, List.reverse_singleton, List.singleton_append, List.dropWhile_cons,
      List.dropLast_concat, List.getLast_append_singleton]
    by_cases hc : c = zcol
    · simp [hc]
    · simp [hc]

theorem trimAll_nf (cs : List (Col r)) : NF (trimAll cs) := by
  intro hne hz
  have hrev : (trimAll cs).reverse = cs.reverse.dropWhile fun c => decide (c = zcol) := by simp [trimAll]
  have hne' : (cs.reverse.dropWhile fun c => decide (c = zcol)) ≠ [] := by
    rw [← hrev]; simpa using hne
  have hhead := List.head_dropWhile_not (fun c => decide (c = zcol)) (l := cs.reverse) hne'
  have : (trimAll cs).getLast hne = (cs.reverse.dropWhile fun c => decide (c = zcol)).head hne' := by
    rw [List.getLast_eq_head_reverse]; congr 1
  rw [this] at hz
  simp [hz] at hhead

theorem trimAll_ind (P : List (Col r) → Prop) (hstep : ∀ cs, (∀ h : cs ≠ [], cs.getLast h = zcol → P cs.dropLast) →
    P cs) : ∀ cs, P cs := by
  intro cs
  induction h : cs.length generalizing cs with
  | zero => exact hstep cs fun hne => absurd (List.eq_nil_of_length_eq_zero h) hne
  | succ n ih =>
    refine hstep cs fun hne _ => ih _ ?_
    rw [List.length_dropLast, h]; rfl

theorem val_dropLast_of_zero (cs : List (Col r)) (h : cs ≠ []) (hz : cs.getLast h = zcol) (i : Fin r) :
    val cs.dropLast i = val cs i := by
  conv_rhs => rw [← List.dropLast_append_getLast h]
  rw [hz]
  generalize cs.dropLast = l
  induction l with
  | nil => simp [val_cons]
  | cons c l ih => rw [List.cons_append, val_cons, val_cons, ih]

theorem val_trimAll (i : Fin r) : ∀ cs : List (Col r), val (trimAll cs) i = val cs i :=
  trimAll_ind _ fun cs ih => by
    rw [trimAll_eq]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      rw [ih h1 h2, val_dropLast_of_zero cs h1 h2 i]
    · rfl

theorem trimAll_length_le : ∀ cs : List (Col r), (trimAll cs).length ≤ cs.length :=
  trimAll_ind _ fun cs ih => by
    rw [trimAll_eq]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := h
      have := ih h1 h2
      simp only [List.length_dropLast] at this; omega
    · exact le_rfl

/-- `normalize`: while the top column is zero, remove it. -/
def normalize : Code r := .loop (.op nopOp) topTest topAcc (.op trimOp)

theorem normalize_det : DetCode (normalize : Code r) trimAll fun cs => (4 * (cs.length + 1) ^ 2 : ℝ≥0∞) := by
  refine DetCode.loop (DetCode.op nopOp) (DetCode.op trimOp) List.length (fun cs h => ?_) trimAll (fun cs => ?_)
    _ (fun cs => ?_)
  · rw [nopOp_apply, topAcc_final] at h
    rw [nopOp_apply, topTest_apply, trimOp_apply]
    simp only [decide_eq_true_eq] at h
    rw [if_pos h]
    obtain ⟨h1, -⟩ := h
    simp only [List.length_dropLast]; have := List.length_pos_of_ne_nil h1; omega
  · rw [nopOp_apply, topAcc_final, topTest_apply, trimOp_apply, trimAll_eq cs]
    by_cases h : ∃ h : cs ≠ [], cs.getLast h = zcol
    · simp [h]
    · simp [h]
  · rw [nopOp_apply, topAcc_final, topTest_apply, trimOp_apply]
    by_cases h : ∃ h : cs ≠ [], cs.getLast h = zcol
    · simp only [h, decide_true, if_true]
      obtain ⟨h1, -⟩ := h
      have hl := List.length_pos_of_ne_nil h1
      rw [List.length_dropLast]
      have key : ((cs.length + 1) + (cs.length + 1) + ((cs.length + 1) + 4 * (cs.length - 1 + 1) ^ 2) : ℕ) ≤
          4 * (cs.length + 1) ^ 2 := by
        obtain ⟨L, hL⟩ : ∃ L, cs.length = L + 1 := ⟨cs.length - 1, by omega⟩
        rw [hL]; simp only [Nat.add_sub_cancel]; nlinarith
      exact_mod_cast key
    · simp only [h, decide_false, Bool.false_eq_true, if_false, add_zero]
      have key : ((cs.length + 1) + (cs.length + 1) : ℕ) ≤ 4 * (cs.length + 1) ^ 2 := by nlinarith
      exact_mod_cast key

end RM

end RegularSampling
