/-
  M5, certified numerics: generic HL loops.

  * `tabI_HT`: `for x < N: body; A[xi] := r`, where the body computes `r = F j` and the index `xi = idx j`;
  * `tab2_HT`: the same over a rectangle, `A[j N₂ + k] = F j k`;
  * `sumL_HT`: `acc := Σ_{j < N} F j` from a body computing `r = F j`.
  The bodies are given as triples; an invariant `Inv` (not mentioning the counters) is carried along.
-/
import RegularSampling.Machine.RM.HLWP
import RegularSampling.Machine.RM.HLCoin

namespace RegularSampling

namespace RM

namespace HL

variable {a b : ℕ} {O L : ℕ}

theorem abs_nat_lt' {v : ℕ} (h : v < O) : |(v : ℤ)| < O := by
  rw [abs_of_nonneg (by positivity)]; exact_mod_cast h

/-- **Tabulating at given indices**: `for x < N: body; A[xi] := r`. -/
theorem tabI_HT (hO1 : 1 ≤ O) (x xn r xi : Fin a) (A : Fin b) (body : HS a b) (N S : ℕ) (F : ℕ → ℤ)
    (idx : ℕ → ℕ) (Inv : St a b → Prop) (hxn : xn ≠ x) (hN : ∀ τ, Inv τ → τ.s xn = N) (hNO : N < O)
    (hidx : ∀ j < N, idx j < L ∧ idx j < O) (hinj : ∀ i < N, ∀ j < N, idx i = idx j → i = j)
    (hF : ∀ j < N, |F j| < O) (hwx : body.wS x = false) (hwA : body.wA A = false)
    (hIx : ∀ τ v, Inv τ → Inv (setS τ x v)) (hIA : ∀ τ j v, j < N → Inv τ → Inv (setA τ A (idx j) v))
    (hb : ∀ j < N, HT O L (fun τ => Inv τ ∧ τ.s x = j) body (fun τ => Inv τ ∧ τ.s r = F j ∧ τ.s xi = idx j) S) :
    HT O L Inv (.loop x (.v xn) (.seq body (.put A (.v xi) (.v r))))
      (fun τ => Inv τ ∧ ∀ j < N, τ.A A (idx j) = F j) (20 + N * (S + 160 + 12 * L + 12)) := by
  refine HT.loop hO1 x (.v xn) _ N _ (fun j τ => Inv τ ∧ τ.s x = j ∧ ∀ i < j, τ.A A (idx i) = F i)
    (fun σ _ hI => ?_) (fun j hj => ?_) (fun τ h => ⟨h.1, h.2.2⟩)
  · simp only [Arg.eval_v, setS_s_apply, if_neg hxn, hN σ hI]
    exact ⟨abs_nat_lt' hNO, by simp, hIx σ 0 hI, by simp, fun i hi => absurd hi (by omega)⟩
  · have h1 := (hb j hj).frame (R := fun τ => τ.s x = j ∧ ∀ i < j, τ.A A (idx i) = F i)
      (fun σ hσ => ⟨(exec_s_frame x body σ hwx).trans hσ.1, fun i hi => by
        rw [exec_A_frame A body σ hwA]; exact hσ.2 i hi⟩)
    have h2 : HT O L (fun τ => (Inv τ ∧ τ.s r = F j ∧ τ.s xi = idx j) ∧ τ.s x = j ∧
        ∀ i < j, τ.A A (idx i) = F i) (.put A (.v xi) (.v r))
        (fun τ => |τ.s x + 1| < O ∧ (Inv (setS τ x (τ.s x + 1)) ∧ (setS τ x (τ.s x + 1)).s x = j + 1 ∧
          ∀ i < j + 1, (setS τ x (τ.s x + 1)).A A (idx i) = F i)) (160 + 12 * L) :=
      HT.put A trivial trivial fun σ _ ⟨⟨hI, hr, hxi⟩, hx, hA⟩ => by
        simp only [Arg.eval_v, hxi, hr, setA_s, hx]
        obtain ⟨hiL, hiO⟩ := hidx j hj
        refine ⟨by positivity, by exact_mod_cast hiL, ?_, hIx _ _ (hIA σ j _ hj hI), by simp, fun i hi => ?_⟩
        · rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]; exact abs_nat_lt' (by omega)
        · simp only [setS_A, setA_A, Int.toNat_natCast]
          by_cases hij : i = j
          · subst hij; simp
          · rw [if_neg (fun h => hij (hinj i (by omega) j hj h.2))]; exact hA i (by omega)
    exact (HT.seq hO1 (h1.pre fun τ h => ⟨⟨h.1, h.2.1⟩, h.2.1, h.2.2⟩) h2).weaken (by omega)

/-- Tabulating at given indices, without a bound on the entries (they are register values). -/
theorem tabI_HT' (hO1 : 1 ≤ O) (x xn r xi : Fin a) (A : Fin b) (body : HS a b) (N S : ℕ) (F : ℕ → ℤ)
    (idx : ℕ → ℕ) (Inv : St a b → Prop) (hxn : xn ≠ x) (hN : ∀ τ, Inv τ → τ.s xn = N) (hNO : N < O)
    (hidx : ∀ j < N, idx j < L ∧ idx j < O) (hinj : ∀ i < N, ∀ j < N, idx i = idx j → i = j)
    (hwx : body.wS x = false) (hwA : body.wA A = false)
    (hIx : ∀ τ v, Inv τ → Inv (setS τ x v)) (hIA : ∀ τ j v, j < N → Inv τ → Inv (setA τ A (idx j) v))
    (hb : ∀ j < N, HT O L (fun τ => Inv τ ∧ τ.s x = j) body (fun τ => Inv τ ∧ τ.s r = F j ∧ τ.s xi = idx j) S) :
    HT O L Inv (.loop x (.v xn) (.seq body (.put A (.v xi) (.v r))))
      (fun τ => Inv τ ∧ ∀ j < N, τ.A A (idx j) = F j) (20 + N * (S + 160 + 12 * L + 12)) := by
  refine HT.loop hO1 x (.v xn) _ N _ (fun j τ => Inv τ ∧ τ.s x = j ∧ ∀ i < j, τ.A A (idx i) = F i)
    (fun σ _ hI => ?_) (fun j hj => ?_) (fun τ h => ⟨h.1, h.2.2⟩)
  · simp only [Arg.eval_v, setS_s_apply, if_neg hxn, hN σ hI]
    exact ⟨abs_nat_lt' hNO, by simp, hIx σ 0 hI, by simp, fun i hi => absurd hi (by omega)⟩
  · have h1 := (hb j hj).frame (R := fun τ => τ.s x = j ∧ ∀ i < j, τ.A A (idx i) = F i)
      (fun σ hσ => ⟨(exec_s_frame x body σ hwx).trans hσ.1, fun i hi => by
        rw [exec_A_frame A body σ hwA]; exact hσ.2 i hi⟩)
    have h2 : HT O L (fun τ => (Inv τ ∧ τ.s r = F j ∧ τ.s xi = idx j) ∧ τ.s x = j ∧
        ∀ i < j, τ.A A (idx i) = F i) (.put A (.v xi) (.v r))
        (fun τ => |τ.s x + 1| < O ∧ (Inv (setS τ x (τ.s x + 1)) ∧ (setS τ x (τ.s x + 1)).s x = j + 1 ∧
          ∀ i < j + 1, (setS τ x (τ.s x + 1)).A A (idx i) = F i)) (160 + 12 * L) :=
      HT.put A trivial trivial fun σ _ ⟨⟨hI, hr, hxi⟩, hx, hA⟩ => by
        simp only [Arg.eval_v, hxi, hr, setA_s, hx]
        obtain ⟨hiL, hiO⟩ := hidx j hj
        refine ⟨by positivity, by exact_mod_cast hiL, ?_, hIx _ _ (hIA σ j _ hj hI), by simp, fun i hi => ?_⟩
        · rw [show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]; exact abs_nat_lt' (by omega)
        · simp only [setS_A, setA_A, Int.toNat_natCast]
          by_cases hij : i = j
          · subst hij; simp
          · rw [if_neg (fun h => hij (hinj i (by omega) j hj h.2))]; exact hA i (by omega)
    exact (HT.seq hO1 (h1.pre fun τ h => ⟨⟨h.1, h.2.1⟩, h.2.1, h.2.2⟩) h2).weaken (by omega)

/-- **Tabulating over a rectangle**: `for x₁ < N₁: for x₂ < N₂: body; A[xi] := r` with `xi = j N₂ + k`. -/
theorem tab2_HT (hO1 : 1 ≤ O) (x₁ x₂ xn₁ xn₂ r xi : Fin a) (A : Fin b) (body : HS a b) (N₁ N₂ S : ℕ)
    (F : ℕ → ℕ → ℤ) (Inv : St a b → Prop) (hxn₁ : xn₁ ≠ x₁) (hxn₂ : xn₂ ≠ x₂) (h12 : x₁ ≠ x₂)
    (hN₁ : ∀ τ, Inv τ → τ.s xn₁ = N₁) (hN₂ : ∀ τ, Inv τ → τ.s xn₂ = N₂) (hNO : N₁ < O) (hNO₂ : N₂ < O)
    (hNL : N₁ * N₂ ≤ L) (hNO' : N₁ * N₂ < O) (hF : ∀ j < N₁, ∀ k < N₂, |F j k| < O)
    (hwx₁ : body.wS x₁ = false) (hwx₂ : body.wS x₂ = false) (hwA : body.wA A = false)
    (hIx₁ : ∀ τ v, Inv τ → Inv (setS τ x₁ v)) (hIx₂ : ∀ τ v, Inv τ → Inv (setS τ x₂ v))
    (hIA : ∀ τ i v, i < N₁ * N₂ → Inv τ → Inv (setA τ A i v))
    (hb : ∀ j < N₁, ∀ k < N₂, HT O L (fun τ => Inv τ ∧ τ.s x₁ = j ∧ τ.s x₂ = k) body
      (fun τ => Inv τ ∧ τ.s x₁ = j ∧ τ.s r = F j k ∧ τ.s xi = j * N₂ + k) S) :
    HT O L Inv (.loop x₁ (.v xn₁) (.loop x₂ (.v xn₂) (.seq body (.put A (.v xi) (.v r)))))
      (fun τ => Inv τ ∧ ∀ j < N₁, ∀ k < N₂, τ.A A (j * N₂ + k) = F j k)
      (20 + N₁ * (20 + N₂ * (S + 160 + 12 * L + 12) + 12)) := by
  have hrow : ∀ j < N₁, ∀ k < N₂, j * N₂ + k < N₁ * N₂ := fun j hj k hk => by nlinarith
  refine HT.loop hO1 x₁ (.v xn₁) _ N₁ _
    (fun j τ => Inv τ ∧ τ.s x₁ = j ∧ ∀ j' < j, ∀ k < N₂, τ.A A (j' * N₂ + k) = F j' k)
    (fun σ _ hI => ?_) (fun j hj => ?_) (fun τ h => ⟨h.1, h.2.2⟩)
  · simp only [Arg.eval_v, setS_s_apply, if_neg hxn₁, hN₁ σ hI]
    exact ⟨abs_nat_lt' hNO, by simp, hIx₁ σ 0 hI, by simp, fun i hi => absurd hi (by omega)⟩
  · -- the inner loop
    have hin := tabI_HT hO1 x₂ xn₂ r xi A body N₂ S (F j) (fun k => j * N₂ + k)
      (fun τ => Inv τ ∧ τ.s x₁ = j ∧ ∀ j' < j, ∀ k < N₂, τ.A A (j' * N₂ + k) = F j' k) hxn₂
      (fun τ h => hN₂ τ h.1) hNO₂ (fun k hk => ⟨(hrow j hj k hk).trans_le hNL, (hrow j hj k hk).trans hNO'⟩)
      (fun i _ k _ h => by omega) (fun k hk => hF j hj k hk) hwx₂ hwA
      (fun τ v ⟨hI, hx, hA⟩ => ⟨hIx₂ τ v hI, by rw [setS_s_apply, if_neg h12]; exact hx, fun j' hj' k hk => hA j' hj' k hk⟩)
      (fun τ k v hk ⟨hI, hx, hA⟩ => ⟨hIA τ _ v (hrow j hj k hk) hI, hx, fun j' hj' k' hk' => by
        rw [setA_A, if_neg (fun h => by have := h.2; nlinarith)]; exact hA j' hj' k' hk'⟩)
      (fun k hk => (((hb j hj k hk).frame (R := fun τ => ∀ j' < j, ∀ k < N₂, τ.A A (j' * N₂ + k) = F j' k)
        (fun σ hσ j' hj' k' hk' => by rw [exec_A_frame A body σ hwA]; exact hσ j' hj' k' hk')).pre
          fun τ h => ⟨⟨h.1.1, h.1.2.1, h.2⟩, h.1.2.2⟩).post fun τ h => ⟨⟨h.1.1, h.1.2.1, h.2⟩, h.1.2.2⟩)
    · exact (hin.post fun τ ⟨⟨hI, hx, hA⟩, hrowj⟩ => ⟨by
        rw [hx, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]; exact abs_nat_lt' (by omega),
        hIx₁ _ _ hI, by simp [hx], fun j' hj' k hk => by
          simp only [setS_A]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
          · exact hA j' h k hk
          · exact hrowj k hk⟩).weaken (by omega)

/-- **Tabulating over a rectangle with stride `M ≥ N₂`**: `A[j M + k] = F j k`. -/
theorem tab2s_HT (hO1 : 1 ≤ O) (x₁ x₂ xn₁ xn₂ r xi : Fin a) (A : Fin b) (body : HS a b) (N₁ N₂ M S : ℕ) (hNM : N₂ ≤ M)
    (F : ℕ → ℕ → ℤ) (Inv : St a b → Prop) (hxn₁ : xn₁ ≠ x₁) (hxn₂ : xn₂ ≠ x₂) (h12 : x₁ ≠ x₂)
    (hN₁ : ∀ τ, Inv τ → τ.s xn₁ = N₁) (hN₂ : ∀ τ, Inv τ → τ.s xn₂ = N₂) (hNO : N₁ < O) (hNO₂ : N₂ < O)
    (hNL : N₁ * M ≤ L) (hNO' : N₁ * M < O) (hF : ∀ j < N₁, ∀ k < N₂, |F j k| < O)
    (hwx₁ : body.wS x₁ = false) (hwx₂ : body.wS x₂ = false) (hwA : body.wA A = false)
    (hIx₁ : ∀ τ v, Inv τ → Inv (setS τ x₁ v)) (hIx₂ : ∀ τ v, Inv τ → Inv (setS τ x₂ v))
    (hIA : ∀ τ i v, i < N₁ * M → Inv τ → Inv (setA τ A i v))
    (hb : ∀ j < N₁, ∀ k < N₂, HT O L (fun τ => Inv τ ∧ τ.s x₁ = j ∧ τ.s x₂ = k) body
      (fun τ => Inv τ ∧ τ.s x₁ = j ∧ τ.s r = F j k ∧ τ.s xi = j * M + k) S) :
    HT O L Inv (.loop x₁ (.v xn₁) (.loop x₂ (.v xn₂) (.seq body (.put A (.v xi) (.v r)))))
      (fun τ => Inv τ ∧ ∀ j < N₁, ∀ k < N₂, τ.A A (j * M + k) = F j k)
      (20 + N₁ * (20 + N₂ * (S + 160 + 12 * L + 12) + 12)) := by
  have hrow : ∀ j < N₁, ∀ k < N₂, j * M + k < N₁ * M := fun j hj k hk => by nlinarith
  refine HT.loop hO1 x₁ (.v xn₁) _ N₁ _
    (fun j τ => Inv τ ∧ τ.s x₁ = j ∧ ∀ j' < j, ∀ k < N₂, τ.A A (j' * M + k) = F j' k)
    (fun σ _ hI => ?_) (fun j hj => ?_) (fun τ h => ⟨h.1, h.2.2⟩)
  · simp only [Arg.eval_v, setS_s_apply, if_neg hxn₁, hN₁ σ hI]
    exact ⟨abs_nat_lt' hNO, by simp, hIx₁ σ 0 hI, by simp, fun i hi => absurd hi (by omega)⟩
  · -- the inner loop
    have hin := tabI_HT hO1 x₂ xn₂ r xi A body N₂ S (F j) (fun k => j * M + k)
      (fun τ => Inv τ ∧ τ.s x₁ = j ∧ ∀ j' < j, ∀ k < N₂, τ.A A (j' * M + k) = F j' k) hxn₂
      (fun τ h => hN₂ τ h.1) hNO₂ (fun k hk => ⟨(hrow j hj k hk).trans_le hNL, (hrow j hj k hk).trans hNO'⟩)
      (fun i _ k _ h => by omega) (fun k hk => hF j hj k hk) hwx₂ hwA
      (fun τ v ⟨hI, hx, hA⟩ => ⟨hIx₂ τ v hI, by rw [setS_s_apply, if_neg h12]; exact hx, fun j' hj' k hk => hA j' hj' k hk⟩)
      (fun τ k v hk ⟨hI, hx, hA⟩ => ⟨hIA τ _ v (hrow j hj k hk) hI, hx, fun j' hj' k' hk' => by
        rw [setA_A, if_neg (fun h => by have := h.2; nlinarith)]; exact hA j' hj' k' hk'⟩)
      (fun k hk => (((hb j hj k hk).frame (R := fun τ => ∀ j' < j, ∀ k < N₂, τ.A A (j' * M + k) = F j' k)
        (fun σ hσ j' hj' k' hk' => by rw [exec_A_frame A body σ hwA]; exact hσ j' hj' k' hk')).pre
          fun τ h => ⟨⟨h.1.1, h.1.2.1, h.2⟩, h.1.2.2⟩).post fun τ h => ⟨⟨h.1.1, h.1.2.1, h.2⟩, h.1.2.2⟩)
    · exact (hin.post fun τ ⟨⟨hI, hx, hA⟩, hrowj⟩ => ⟨by
        rw [hx, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]; exact abs_nat_lt' (by omega),
        hIx₁ _ _ hI, by simp [hx], fun j' hj' k hk => by
          simp only [setS_A]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
          · exact hA j' h k hk
          · exact hrowj k hk⟩).weaken (by omega)

/-- A fold: `acc := c₀; for x < N: body; acc := acc ∘ r`. -/
def foldL (o : Op) (c₀ : ℤ) (acc x xn r : Fin a) (body : HS a b) : HS a b :=
  .seq (.op acc .add (.c c₀) (.c 0)) (.loop x (.v xn) (.seq body (.op acc o (.v acc) (.v r))))

/-- **Folds**: the accumulator runs through `G 0 = c₀`, `G (j + 1) = G j ∘ F j`, where the body computes
`r = F j`. -/
theorem foldL_HT (hO1 : 1 ≤ O) (o : Op) (ho : ¬ (o = .div ∨ o = .mod)) (c₀ : ℤ) (acc x xn r : Fin a)
    (body : HS a b) (N S : ℕ) (F G : ℕ → ℤ) (Inv : St a b → Prop) (hxn : xn ≠ x) (hax : acc ≠ x)
    (hxna : xn ≠ acc) (hra : r ≠ acc) (hN : ∀ τ, Inv τ → τ.s xn = N) (hNO : N < O) (hc : |c₀| < O)
    (hG0 : G 0 = c₀) (hGs : ∀ j < N, G (j + 1) = o.f (G j) (F j)) (hGO : ∀ j ≤ N, |G j| < O)
    (hwx : body.wS x = false) (hwa : body.wS acc = false)
    (hIx : ∀ τ v, Inv τ → Inv (setS τ x v)) (hIa : ∀ τ v, Inv τ → Inv (setS τ acc v))
    (hb : ∀ j < N, HT O L (fun τ => Inv τ ∧ τ.s x = j) body (fun τ => Inv τ ∧ τ.s r = F j) S) :
    HT O L Inv (foldL o c₀ acc x xn r body) (fun τ => Inv τ ∧ τ.s acc = G N) (100 + N * (S + 92)) := by
  have h0 : HT O L Inv (.op acc .add (.c c₀) (.c 0) : HS a b) (fun τ => Inv τ ∧ τ.s acc = G 0) 80 :=
    HT.op acc .add (Arg.ok_c hc) (Arg.ok_c (by simp; omega)) fun σ _ hI => by
      simp only [Arg.eval_c, Op.f, add_zero]
      exact ⟨hc, by decide, hIa σ _ hI, by simp [hG0]⟩
  have hl : HT O L (fun τ => Inv τ ∧ τ.s acc = G 0) (.loop x (.v xn) (.seq body (.op acc o (.v acc) (.v r))))
      (fun τ => Inv τ ∧ τ.s acc = G N) (20 + N * (S + 80 + 12)) := by
    refine HT.loop hO1 x (.v xn) _ N _ (fun j τ => Inv τ ∧ τ.s x = j ∧ τ.s acc = G j)
      (fun σ _ ⟨hI, ha⟩ => ?_) (fun j hj => ?_) (fun τ h => ⟨h.1, h.2.2⟩)
    · simp only [Arg.eval_v, setS_s_apply, if_neg hxn, hN σ hI]
      exact ⟨abs_nat_lt' hNO, by simp, hIx σ 0 hI, by simp, by simp only [setS_s_apply, if_neg hax]; exact ha⟩
    · have h1 := (hb j hj).frame (R := fun τ => τ.s x = j ∧ τ.s acc = G j)
        (fun σ hσ => ⟨(exec_s_frame x body σ hwx).trans hσ.1, (exec_s_frame acc body σ hwa).trans hσ.2⟩)
      have h2 : HT O L (fun τ => (Inv τ ∧ τ.s r = F j) ∧ τ.s x = j ∧ τ.s acc = G j) (.op acc o (.v acc) (.v r))
          (fun τ => |τ.s x + 1| < O ∧ (Inv (setS τ x (τ.s x + 1)) ∧ (setS τ x (τ.s x + 1)).s x = j + 1 ∧
            (setS τ x (τ.s x + 1)).s acc = G (j + 1))) 80 :=
        HT.op acc o trivial trivial fun σ _ ⟨⟨hI, hr⟩, hx, ha⟩ => by
          simp only [Arg.eval_v, ha, hr]
          refine ⟨by rw [← hGs j hj]; exact hGO _ (by omega), fun h => absurd h ho, ?_, ?_⟩
          · rw [setS_s_apply, if_neg (Ne.symm hax), hx, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; rfl]
            exact abs_nat_lt' (by omega)
          · refine ⟨hIx _ _ (hIa σ _ hI), ?_, ?_⟩
            · simp only [setS_s_apply, if_pos rfl, if_neg (Ne.symm hax), hx]; push_cast; ring
            · rw [setS_s_apply, if_neg hax, setS_s_apply, if_pos rfl, hGs j hj]
      exact (HT.seq hO1 (h1.pre fun τ h => ⟨⟨h.1, h.2.1⟩, h.2.1, h.2.2⟩) h2).weaken (by omega)
  exact (HT.seq hO1 h0 hl).weaken (by nlinarith)

end HL

end RM

end RegularSampling
